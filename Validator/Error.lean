module

public import Bdd.Parser
public import ParseIt.Input

import Mathlib.Data.Nat.Notation
import Mathlib.Data.String.Defs

namespace Validator

/-! # Error Handling for Parsing and Validation
This file implements error handling for the parsers and the validator.
-/

/-- Line number, column, and text of the line that contains position `pos`. -/
def lineInfo (s : String.Slice) (pos : String.Pos.Raw) : Nat × Nat × String :=
  let pos := s.pos! pos
  -- lines before `pos` in reverse order
  -- TODO : there is currently a bug in `revSplit`, check whether it has been fixed.
  -- https://github.com/leanprover/lean4/issues/16305
  let before := (s.sliceTo pos).revSplit '\n'
  -- lines after `pos`
  let after := (s.sliceFrom pos).split '\n'
  let lineNo := before.length
  -- first part of the current line
  let pre := before.first?.getD ""
  let col := pre.positions.length
  -- last part of the current line
  let post := after.first?.getD ""
  (lineNo, col, pre.toString ++ post.toString)

public inductive IndexType
  | Action
  | ActionSet
  | StateSet
  | Knowledge
  | Bdd

public instance : ToString IndexType where
  toString
  | .Action => "action"
  | .ActionSet => "action set"
  | .StateSet => "state set"
  | .Knowledge => "knowledge"
  | .Bdd => "bdd"

public inductive StateSetFormalism
| bdd
| horn
| mods
  deriving DecidableEq

public instance : ToString StateSetFormalism where
  toString
  | .bdd => "BDD"
  | .horn => "Horn"
  | .mods => "MODS"

/-- The type of errors used in the certificate parser and checker. -/
public inductive Error
  /-- The certificate is invalid because there is no identifier `Eᵢ` for type `T`. -/
  | invalidId (T : IndexType) (Eᵢ : ℕ)
  /-- The certificate is invalid because the given identifers are invalid for type `T`. -/
  | invalidIds (T : IndexType) (ids : List ℕ)
  /-- The certificate is invalid because some id in the certificat did not match the expected id. -/
  | unexpectedId (T : IndexType) (expected found : ℕ)
  /--
  The certificate is invalid because the expression with `Eᵢ` was used when an expression with a
  different format was expected.
  -/
  | unexpected (T : IndexType) (Eᵢ : ℕ) (expected found : String)
  /-
  The certificate is invalid because it falsely caimed that the set with id `E1ᵢ` is a subset of the
  one with id `E2ᵢ`.
  -/
  | notSubset (T : IndexType) (E1ᵢ E2ᵢ : ℕ)
  /-
  The certificate tried to apply the rule `B4` with a combination of formalisms that is not
  supported.
  -/
  | unsupportedB4 (R R' : StateSetFormalism)
  /- The certificate did not claim unsolvability of the planning task. -/
  | noUnsolvability
  /-- An error occured while parsing a bdd file. -/
  | bddError (e : BddParser.ParserError)
  /-- The parsed bdd has the wrong number of variables -/
  | incorrectBddVars (expected found : ℕ)
  /-- The variable ordering given in a bdd-file is not supported. -/
  | unsupportedVariableOrder {n} (vars : Vector (Fin n) n)
  /-- The certificate referred to a bdd file that is unknown to the checker -/
  | unknownBddFile (path : System.FilePath)
  /-- An unexpected character was found at the given position while parsing the string `s`. -/
  | parseUnexpected (s : String.Slice) (pos : String.Pos.Raw)
  /--
  Add an error message to the error `e`, with the possibility of specifiying the position in case
  of a parsing error.
  -/
  | addMessage (e : Error) (pos : Option (String.Slice × String.Pos.Raw)) (msg : String)

namespace Error

public instance : ParseIt.Error Error ParseIt.CharIterator Char where
  unexpected it _ := .parseUnexpected it.internalState.slice it.internalState.pos.offset
  addMessage e it m := .addMessage e (some (it.internalState.slice, it.internalState.pos.offset)) m

/-- Format the given error. -/
def format : Error →  Std.Format
  | invalidId T found =>
    f!"There is no {T} with identifier #{found}."
  | invalidIds T found =>
    f!"The following {T} identifiers are invalid:\n{found}."
  | unexpectedId T expected found =>
    f!"Expected {T} with identifier #{expected}, but found #{found}."
  | unexpected T id expected found =>
    f!"The {T} with identifier #{id} is expect to be {expected}, but it is {found}."
  | notSubset T id1 id2 =>
    f!"The {T} #{id1} is not a subset of #{id2}."
  | unsupportedB4 R1 R2 =>
    f!"The rule B4 is not supported when the left-hand-side is a {R1}-formula and\
      the right-hand-side is a {R2}-formula."
  | noUnsolvability => "The certificate does not prove unsolvability."
  | bddError e => f!"An error occured while parsing the bdds:\n{e}"
  | incorrectBddVars expected found =>
    f!"The parsed bdd is expected to have {expected} variables, but it has {found}."
  | unsupportedVariableOrder vars =>
    f!"The variable ordering in the bdd file is {vars}, \
      but currently only 0...{vars.size - 1} is supported."
  | unknownBddFile path =>
    f!"The checker referred to bdds in the file {path}, \
      but the file is not known to the checker."
  | parseUnexpected s pos =>
    let ⟨k, offset, line⟩ := lineInfo s pos
    f!"Unexpect character on line {k}:\n{line}\n{String.replicate offset ' '}^\n"
  | addMessage e none msg => msg ++ .indentD e.format
  | addMessage e (some (s, pos)) msg =>
    let ⟨n, k, _⟩ := lineInfo s pos
    f!"{msg} (line {n}, pos {k})" ++ .indentD e.format

@[no_expose]
public instance : Std.ToFormat Error where
  format := Error.format

end Error

public abbrev Result.{u} (α : Type u) (p : α → Prop) := Except Error { a // p a }

public abbrev ResultProp (p : Prop) := Result Unit (fun _ ↦ p)

public def withErrorMessage {α p} : Option String →  Result α p → Result α p
| none, res => res
| some msg, res => try res catch e => throw (Validator.Error.addMessage e none msg)

end Validator
