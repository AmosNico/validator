module

public import Validator.Certificate.Certificate

import ParseIt.Char
import Validator.Error

/-! # Parser for Certificates
This file contains a parser for parsing certificates for the proof system.
-/

open ParseIt STRIPS Validator Knowledge
  DeadKnowledge UnsolvableKnowledge ActionSubsetKnowledge StateSubsetKnowledge

namespace ParseIt

variable {ε ι τ : Type u} [Std.Iterator ι Id τ] [ParseIt.Error ε ι τ] {m} [Monad m]

/--
For each tuple `(p, p')` in `ps`, try the parser `p` in order (with backtracking) until one
succeeds. Then run the corresponding parser `p'` and return its result.
-/
def cases {α β} : (ps : List (ParserT ε ι τ m β × ParserT ε ι τ m α)) → ParserT ε ι τ m α
  | [] => throwUnexpected
  | (p, p') :: ps => do
    match ← tryCatch (Sum.inl <$> p) (fun e => pure (.inr e)) with
    | .inl _ => return ← p'
    | .inr _ => cases ps

/--
`sepNoEndByN p sep` parses `n` occurrences of `p`, separated `sep` but without a trailing
`sep`, returns the vector of values returned by `p`.
-/
@[inline]
def sepNoEndByN {β α} (n : ℕ) (sep : ParserT ε ι τ m β) (p : ParserT ε ι τ m α) :
    ParserT ε ι τ m (Vector α n) :=
  Vector.ofFnM (fun i ↦ if i.val = 0 then p else sep *> p)

def liftParser {ε' α} (f : ε → ε') (p : Parser ε ι τ α) : ParserT ε' ι τ m α :=
  fun s ↦ match p.run s with
  | .ok rest progress value => pure <| .ok rest progress value
  | .error e => pure <| .error <| f e

end ParseIt

namespace Validator.Certificate

public structure BddManager {n} (pt : PlanningTask n) where
  private bdds : Std.HashMap System.FilePath (Array (StateSetExpr pt))

public def BddManager.get? {n} {pt : PlanningTask n} (M : BddManager pt)
    (path : System.FilePath) (id : ℕ) : Except Error (StateSetExpr pt) := do
  let some bdds := M.bdds[path]?
    | throw <| .unknownBddFile path
  let some B := bdds[id]?
    | throw <| .invalidId .Bdd id
  return B

/--
The certificate parser uses the `IO` monad to read files containing Bdds,
and the state monad with a `BddManager` to store them.
-/
abbrev Parser := ParseIt.Parser Error ParseIt.CharIterator Char

variable {n} {pt : PlanningTask n}

def dropSpaces : Parser Unit :=
  dropMany (Char.char ' ')

def dropSpaces1 : Parser Unit :=
  dropMany1 (Char.char ' ')

-- TODO : check whether allowing semicoloms makes sense
def dropEol : Parser Unit :=
  dropSpaces <* ParseIt.optional (Char.char ';') <* Char.eol

def dropString (s : String) : Parser Unit :=
  Char.string s *> dropSpaces

-- TODO : rename
def readLine {α} (s : String) (p : Parser α) : Parser α :=
  dropString s *> p <* dropEol

def dropLine : Parser Unit :=
  dropUntil Char.eol anyToken *> pure ()

def parseWord : Parser String := do
  let stop : Parser Unit := dropSpaces1 <|> (lookAhead Char.eol *> pure ())
  let ⟨⟨l⟩, _⟩ ← takeUntil stop anyToken
  return String.ofList l

def parseNat : Parser ℕ :=
  Char.ASCII.parseNat

def parseFin (n : ℕ) : Parser (Fin n) := do
  let i ← Char.ASCII.parseNat
  if h : i < n then
    return ⟨i, h⟩
  else
    throwUnexpectedWithMessage none s!"Expected a natural number less than {n}."

def parseListNat : Parser (List ℕ) := do
  let n ← parseNat
  let ⟨l⟩ ← take n parseNat
  return l

/--
For each of the pairs `(s, p)` in `ps`, try to parse the string `s`. If it succeeds,
run the parser `p`, otherwise proceed with the next pair in the list.
-/
def parseCases {α} (ps : List (String × Parser α)) : Parser α :=
  cases <| ps.map fun ⟨s, p⟩ ↦ (dropString s, p)

instance {α p} : Coe (Result α p) (Parser { a : α // p a }) where
  coe
  | .ok a => pure a
  | .error e => throw e

def parseActionSetExpr (idx : ℕ) : Parser ActionSetExpr :=
  readLine (toString idx) <| parseCases [
    ("b", return ActionSetExpr.enum (← parseListNat)),
    ("u", return ActionSetExpr.union (← parseNat) (← parseNat)),
    ("a", return ActionSetExpr.all)
  ]

def parseConstStateSetExpr : Parser (StateSetExpr pt) :=
  parseCases [
    ("e", return StateSetExpr.empty),
    ("i", return StateSetExpr.init),
    ("g", return StateSetExpr.goal)
  ]

def parseBDD {n} (pt : PlanningTask n) : Parser (StateSetExpr pt) := do
  let B ← liftParser Error.bddError BddParser.parseBdd'
  let B ← liftExcept <| BDD.init n B
  return StateSetExpr.bdd B

def parseBDDs : Parser (Array (StateSetExpr pt)) := do
  -- First line contains the variable ordering. For now it is assumed to be 0, ..., n - 1
  let varOrder ← sepNoEndByN n dropSpaces1 (parseFin n)
  if varOrder ≠ Vector.finRange n then
    throw <| .unsupportedVariableOrder varOrder
  let ⟨Bs, _⟩ ← takeUntil endOfInput (parseBDD pt)
  return Bs

public def parseBddFile (path : System.FilePath) : IO (BddManager pt) := do
  let content ← IO.FS.readFile path
  let p := ParseIt.withErrorMessage s!"The certificate at \"{path}\" is not valid:\n" <|
    parseBDDs
  match p.run <| CharIterator.ofSlice content with
  | .ok _ _ res => return ⟨{(path, res)}⟩
  | .error e => throw <| IO.userError (Std.ToFormat.format e).pretty

def parseBdd (M : BddManager pt) : Parser (StateSetExpr pt) := do
  let path ← System.FilePath.mk <$> parseWord
  let idx ← parseNat
  liftExcept <| M.get? path idx

def parsePosLiteral : Parser { l : Literal (2 * n) // Even l.1.val } := do
  let i ← parseNat
  -- The variables in dimacs format start counting with 1, whereas we start with 0
  -- Immediately make the variables unprimed.
  if h : 0 < i && i < n + 1
  then return ⟨⟨⟨2 * (i - 1), by grind⟩, true⟩, by grind⟩
  else ParseIt.throwUnexpected

def parseNegLiteral : Parser { l : Literal (2 * n) // Even l.1.val } := do
  let i ← dropString "-" *> parseNat
  if h : 0 < i && i < n + 1
  then return ⟨⟨⟨2 * (i - 1), by grind⟩, false⟩, by grind⟩
  else ParseIt.throwUnexpected

def parseLiteral : Parser { l : Literal (2 * n) // Even l.1.val } :=
  ParseIt.withErrorMessage "Parsing a literal."
    (parsePosLiteral <|> parseNegLiteral)

def parseClause : Parser { γ : Clause (2 * n) // γ.vars.IsUnprimed } := do
  let ⟨γ, ()⟩ ← takeUntil (dropString "0") parseLiteral
  return ⟨γ.unattach.toList, by simp [VarSet.IsUnprimed]; grind⟩

def parseCNF : Parser { φ : CNF (2 * n) // φ.vars.IsUnprimed } :=
  ParseIt.withErrorMessage "Parsing CNF-formula in DIMACS format" do
    dropString "p" *> dropString "cnf" *> dropString (toString n)
    let nb_clauses ← parseNat
    let as ← take nb_clauses parseClause
    return ⟨as.unattach.toList, by simp [VarSet.IsUnprimed]; grind⟩

def parseHorn : Parser (StateSetExpr pt) := do
  let ⟨φ, h1⟩ ← parseCNF
  match h : Horn.fromCNF φ with
  | none => throwUnexpectedWithMessage none "The given CNF-formula is not a Horn-formula."
  | some ψ =>
    have h2 : (Formula.vars ψ).IsUnprimed := by
      apply Horn.vars_fromCNF at h
      simp_all only [VarSet.IsUnprimed, VarSet.subset_iff, implies_true]
    return StateSetExpr.horn ⟨ψ, h2⟩

def parseMods : Parser (StateSetExpr pt) :=
  sorry

def parseStateSetExpr (M : BddManager pt) (idx : ℕ) : Parser (StateSetExpr pt) :=
  readLine (toString idx) <| parseCases [
    ("c", parseConstStateSetExpr),
    ("b", parseBdd M),
    ("h", parseHorn),
    ("e", parseMods),
    ("n", return StateSetExpr.neg (← parseNat)),
    ("i", return StateSetExpr.inter (← parseNat) (← parseNat)),
    ("u", return StateSetExpr.union (← parseNat) (← parseNat)),
    ("p", return StateSetExpr.progr (← parseNat) (← parseNat)),
    ("r", return StateSetExpr.regr (← parseNat) (← parseNat)),
  ]

def parseDeadKnowledge : Parser Knowledge := do
  let Sᵢ ← parseNat
  dead Sᵢ <$> parseCases [
    ("ed", return ED Sᵢ),
    ("ud", return UD Sᵢ (← parseNat) (← parseNat)),
    ("sd", return SD Sᵢ (← parseNat) (← parseNat)),
    ("pg", return PG Sᵢ (← parseNat) (← parseNat) (← parseNat)),
    ("pi", return PI Sᵢ (← parseNat) (← parseNat) (← parseNat)),
    ("rg", return RG Sᵢ (← parseNat) (← parseNat) (← parseNat)),
    ("ri", return RI Sᵢ (← parseNat) (← parseNat) (← parseNat))
  ]

def parseUnsolvableKnowledge : Parser Knowledge :=
  unsolvable <$> parseCases [
    ("ci", return CI (← parseNat)),
    ("cg", return CG (← parseNat))
  ]

def parseSubsetKnowledge : Parser  Knowledge := do
  let Eᵢ ← parseNat
  let E'ᵢ ← parseNat
  parseCases [
    ("urs", return stateSubset Eᵢ E'ᵢ (URS Eᵢ E'ᵢ)),
    ("ura", return actionSubset Eᵢ E'ᵢ (URA Eᵢ E'ᵢ)),
    ("uls", return stateSubset Eᵢ E'ᵢ (ULS Eᵢ E'ᵢ)),
    ("ula", return actionSubset Eᵢ E'ᵢ (ULA Eᵢ E'ᵢ)),
    ("irs", return stateSubset Eᵢ E'ᵢ (IRS Eᵢ E'ᵢ)),
    ("ils", return stateSubset Eᵢ E'ᵢ (ILS Eᵢ E'ᵢ)),
    ("dis", return stateSubset Eᵢ E'ᵢ (DIS Eᵢ E'ᵢ)),
    ("sus", return stateSubset Eᵢ E'ᵢ (SUS Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("sua", return actionSubset Eᵢ E'ᵢ (SUA Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("sis", return stateSubset Eᵢ E'ᵢ (SIS Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("sts", return stateSubset Eᵢ E'ᵢ (STS Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("sta", return actionSubset Eᵢ E'ᵢ (STA Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("at", return stateSubset Eᵢ E'ᵢ (AT Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("au", return stateSubset Eᵢ E'ᵢ (AU Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("pt", return stateSubset Eᵢ E'ᵢ (PT Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("pu", return stateSubset Eᵢ E'ᵢ (PU Eᵢ E'ᵢ (← parseNat) (← parseNat))),
    ("pr", return stateSubset Eᵢ E'ᵢ (PR Eᵢ E'ᵢ (← parseNat))),
    ("rp", return stateSubset Eᵢ E'ᵢ (RP Eᵢ E'ᵢ (← parseNat))),
    ("b1", return stateSubset Eᵢ E'ᵢ (B1 Eᵢ E'ᵢ)),
    ("b2", return stateSubset Eᵢ E'ᵢ (B2 Eᵢ E'ᵢ)),
    ("b3", return stateSubset Eᵢ E'ᵢ (B3 Eᵢ E'ᵢ)),
    ("b4", return stateSubset Eᵢ E'ᵢ (B4 Eᵢ E'ᵢ)),
    ("b5", return actionSubset Eᵢ E'ᵢ (B5 Eᵢ E'ᵢ)),
  ]

def parseKnowledge (idx : ℕ) : Parser Knowledge :=
  readLine (toString idx) <| parseCases [
    ("d", parseDeadKnowledge),
    ("u", parseUnsolvableKnowledge),
    ("s", parseSubsetKnowledge)
  ]

partial def parseCertificate (M : BddManager pt)
    (C : optParam (Certificate pt) (Certificate.mk #[] #[] #[])) : Parser (Certificate pt) :=
  ParseIt.cases [
    (dropString "a", do
      let A ← parseActionSetExpr C.actions.size
      parseCertificate M {C with actions := C.actions.push A}),
    (dropString "e", do
      let S ← parseStateSetExpr M C.states.size
      parseCertificate M {C with states := C.states.push S}),
    (dropString "k", do
      let K ← parseKnowledge C.knowledge.size
      parseCertificate M {C with knowledge := C.knowledge.push K}),
    (dropString "#", dropLine *> parseCertificate M C),
    (dropEol, parseCertificate M C),
    (ParseIt.endOfInput, return C)
  ]

/--
Try to read the file at the given path, and try to parse it into a certificate for the planing
task `pt`. Each line of the certificate is expected to either be an action set expression,
a state set expression, a piece of knowledge or a comment (starting with `#`).

Action set expressions have the following formats, where `<AID>` stands for action set ID.
The action set ID after `a` is the ID of the action set itself, it should start at 0 and
increase by one for each action set expression.

    a <AID> b <amount of actions> <list of action IDs>         (list of actions)
    a <AID> u <AID left> <AID right>                           (union of actions)
    a <AID> a                                                  (set of all actions)

State set expressions have the following formats, where `<SID>` stands for state set ID.
The state set ID after `e` is the ID of the state set itself, it should start at 0 and
increase by one for each state set expression.

    e <SID> c e                                                 (constant empty set)
    e <SID> c i                                                 (constant initial state set)
    e <SID> c g                                                 (constant goal set)
    e <SID> b <bdd_filename> <bdd_index>                        (bdd set)
    e <SID> h <discription in DIMACS>                           (horn set)
    e <SID> e <TODO>                                            (MODS set)
    e <SID> n <ID of negated state set>                         (negation)
    e <SID> i <SID left> <SID right>                            (intersection)
    e <SID> u <SID left> <SID right>                            (union)
    e <SID> p <SID> <AID>                                       (progression)
    e <SID> r <SID> <AID>                                       (regression)

Knowledge expressions have the following formats, where `<KID>` stands for knowledge ID.
The knowledge ID after `k` is the ID of the knowledge itself, it should start at 0 and
increase by one for each piece of knowledge. For dead knowledge, the ID after `d` is the
ID of state set that is dead, and for subset knowledge the IDs after `s` are the IDs
corresponding to the left and right state set. The knowledge IDs after the rule are the IDs
of the premises.

    k <KID> d <SID> ed                                          (empty set dead)
    k <KID> d <SID> ud <KID> <KID>                              (union dead)
    k <KID> d <SID> sd <KID> <KID>                              (subset dead)
    k <KID> d <SID> pg <KID> <KID> <KID>                        (progression goal)
    k <KID> d <SID> pi <KID> <KID> <KID>                        (progression initial)
    k <KID> d <SID> sd <KID> <KID> <KID>                        (regression goal)
    k <KID> d <SID> pg <KID> <KID> <KID>                        (regression initial)
    k <KID> u ci <KID>                                          (conclusion initial)
    k <KID> u cg <KID>                                          (conclusion goal)
    k <KID> s <SID> <SID> urs                                   (union right state)
    k <KID> s <AID> <AID> ura                                   (union right action)
    k <KID> s <SID> <SID> uls                                   (union left state)
    k <KID> s <AID> <AID> ula                                   (union left action)
    k <KID> s <SID> <SID> irs                                   (intersection right state)
    k <KID> s <SID> <SID> ils                                   (intersection left state)
    k <KID> s <SID> <SID> dis                                   (distributivity state)
    k <KID> s <SID> <SID> sus <KID> <KID>                       (subset union state)
    k <KID> s <AID> <AID> sua <KID> <KID>                       (subset union action)
    k <KID> s <SID> <SID> sis <KID> <KID>                       (subset intersection state)
    k <KID> s <SID> <SID> sts <KID> <KID>                       (subset transitivity state)
    k <KID> s <AID> <AID> sta <KID> <KID>                       (subset transitivity action)
    k <KID> s <SID> <SID> at <KID> <KID>                        (action transitivity)
    k <KID> s <SID> <SID> au <KID> <KID>                        (action union)
    k <KID> s <SID> <SID> pt <KID> <KID>                        (progression transitivity)
    k <KID> s <SID> <SID> pu <KID> <KID>                        (progression union)
    k <KID> s <SID> <SID> pr <KID>                              (progression regression)
    k <KID> s <SID> <SID> rp <KID>                              (regression progression)
    k <KID> s <SID> <SID> b1                                    (basic statement 1)
    k <KID> s <SID> <SID> b2                                    (basic statement 2)
    k <KID> s <SID> <SID> b3                                    (basic statement 3)
    k <KID> s <SID> <SID> b4                                    (basic statement 4)
    k <KID> s <AID> <AID> b5                                    (basic statement 5)
-/
public def parse {n} {pt : PlanningTask n} (M : BddManager pt) (path : System.FilePath) :
    IO (Certificate pt) := do
  let content ← IO.FS.readFile path
  let p := ParseIt.withErrorMessage s!"The certificate at \"{path}\" is not valid:\n" <|
    parseCertificate M
  match p.run <| CharIterator.ofSlice content with
  | .ok _ _ res => return res
  | .error e => throw <| IO.userError (Std.ToFormat.format e).pretty

end Validator.Certificate
