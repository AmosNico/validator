module

public import Strips.VarSet

/-! # Basic definitions for formulas
This file provides definitions and lemmas for
models, literals, clauses, cubes, CNF-formulas and DNF-formulas.
-/

namespace Validator

public section

open STRIPS (VarSet)

/-! ## Model -/

/--
`Model` is usually in the in the context of a formula, where it represents a model of this formula,
i.e. an assignment of variables making the formula true.
It is used to show the correctness of operations.
-/
abbrev Model n := Fin n → Prop

/-- A set of models. -/
abbrev Models n := Set (Model n)

/-! ## Literal -/

/--
A Literal is a variable `i` (represented by `(i, true)`) or
its negation (represented by `(i, false)`).
-/
@[unbox, ext]
structure Literal (n : ℕ) where
  var : Fin n
  isPos : Bool
deriving DecidableEq

namespace Literal

def models {n} : Literal n → Models n
  | ⟨i, true⟩ => { M | M i }
  | ⟨i, false⟩ => { M | ¬M i }

lemma mem_models {n} (l : Literal n) M : M ∈ l.models ↔ (M l.var ↔ l.isPos) := by
  simp [models]
  split
  all_goals simp

lemma forall_iff {n} {p : Literal n → Prop} : (∀ l, p l) ↔ ∀ i b, p ⟨i, b⟩ :=
  ⟨fun h i isPos ↦ h ⟨i, isPos⟩, fun h ⟨i, isPos⟩ ↦ h i isPos⟩

lemma exists_iff {n} {p : Literal n → Prop} : (∃ l, p l) ↔ ∃ i b, p ⟨i, b⟩ :=
  ⟨fun ⟨⟨i, isPos⟩, h⟩ ↦ ⟨i, isPos, h⟩, fun ⟨i, isPos, h⟩ ↦ ⟨⟨i, isPos⟩, h⟩⟩

def negate {n} (l : Literal n) : Literal n :=
  ⟨l.var, !l.isPos⟩

lemma negate_eq {n} (l : Literal n) : l.negate = ⟨l.var, !l.isPos⟩ := (rfl)

@[simp]
lemma isPos_negate {n} (l : Literal n) : l.negate.isPos = !l.isPos := (rfl)

@[simp]
lemma var_negate {n} (l : Literal n) : l.negate.var = l.var := (rfl)

@[simp]
lemma models_negate {n} (l : Literal n) : l.negate.models = l.modelsᶜ := by
  simp only [models, negate]
  grind only [= Set.mem_compl_iff, usr Set.mem_ofPred_eq]

lemma eq_or_eq_negate_iff_var_eq {n} {l l' : Literal n} :
    l.var = l'.var ↔ l = l' ∨ l = l'.negate := by
  simp only [Literal.ext_iff, var_negate, isPos_negate]
  grind only

end Literal

/-! ## Clause -/

/-- A clause is a disjuction of literals. -/
abbrev Clause n := List (Literal n)

namespace Clause

def models {n} (γ : Clause n) : Models n :=
  { M | ∃ l ∈ γ, M ∈ l.models }

@[simp]
lemma mem_models {n} (γ : Clause n) M : M ∈ γ.models ↔ ∃ l ∈ γ, M ∈ l.models := by
  simp [models]

@[simp]
lemma models_nil {n} : models ([] : Clause n) = ∅ := by
  simp only [models, List.not_mem_nil, false_and, exists_false, Set.ofPred_false]

@[simp]
lemma models_append {n} (γ1 γ2 : Clause n) : models (γ1 ++ γ2) = γ1.models ∪ γ2.models := by
  ext M
  grind only [models, List.mem_append, Set.mem_ofPred_eq, Set.mem_union]

def vars {n} (γ : Clause n) : VarSet n :=
  VarSet.ofList (γ.map Literal.var)

@[simp]
lemma mem_vars {n} (γ : Clause n) {i} : i ∈ γ.vars ↔ ∃ l ∈ γ, l.var = i := by
  simp only [vars, VarSet.mem_ofList, List.mem_map]

@[simp]
lemma vars_cons {n} (γ : Clause n) {l} : Clause.vars (l :: γ) = γ.vars.insert l.var := by
  ext i
  grind only [vars, VarSet.mem_insert, List.map_cons, VarSet.mem_ofList, List.mem_cons]

end Clause

/-! ## Cube -/

/-- A cube is a conjunction of literals. -/
abbrev Cube n := List (Literal n)

namespace Cube

def models {n} (δ : Cube n) : Models n :=
  { M | ∀ l ∈ δ, M ∈ l.models }

@[simp]
lemma mem_models {n} (δ : Cube n) M : M ∈ δ.models ↔ ∀ l ∈ δ, M ∈ l.models := by
  simp [models]

@[simp]
lemma models_append {n} (δ1 δ2 : Cube n) : models (δ1 ++ δ2) = δ1.models ∩ δ2.models := by
  ext M
  grind only [models, List.mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]

@[simp]
lemma models_nil {n} : models ([] : Cube n) = Set.univ := by
  simp only [models, List.not_mem_nil, IsEmpty.forall_iff, implies_true, Set.ofPred_true]

@[simp]
lemma models_cons {n l} (δ : Cube n) : models (l :: δ) = l.models ∩ δ.models := by
  ext M
  simp only [models, List.mem_cons, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff]

def vars {n} (δ : Cube n) : VarSet n :=
  VarSet.ofList (δ.map Literal.var)

@[simp]
lemma mem_vars {n} (δ : Cube n) i : i ∈ δ.vars ↔ ∃ l ∈ δ, i = l.var := by
  grind only [vars, Literal, VarSet.mem_ofList, List.mem_map]

@[simp]
lemma vars_cons {n} (δ : Cube n) {l} : Cube.vars (l :: δ) = δ.vars.insert l.var := by
  ext i
  grind only [vars, VarSet.mem_insert, List.map_cons, VarSet.mem_ofList, List.mem_cons]

-- TODO : remove
lemma vars_append {n} (δ δ' : Cube n) : Cube.vars (δ ++ δ') = δ.vars ∪ δ'.vars := by
  ext i
  grind only [vars, VarSet.mem_union, VarSet.mem_ofList, = List.map_append, = List.mem_append]

def consistent {n} (δ : Cube n) : Bool :=
  δ.all fun l ↦ l.negate ∉ δ

lemma consistent_iff {n} {δ : Cube n} : δ.consistent ↔ δ.models.Nonempty := by
  simp only [consistent, decide_not, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
  simp only [Set.nonempty_def, mem_models, Literal.mem_models]
  constructor
  · intro h1
    use fun i ↦ ⟨i, true⟩ ∈ δ
    rintro ⟨v, b⟩ h2
    grind only [Literal.negate]
  · rintro ⟨M, h1⟩ l h2 h3
    have h4 := h1 l.negate h3
    simp only [Literal.negate] at h4
    grind only

end Cube

/-- The negation of a clause -/
def Clause.neg {n} (γ : Clause n) : Cube n :=
  γ.map Literal.negate

lemma Clause.models_neg {n} {γ : Clause n} : γ.neg.models = γ.modelsᶜ := by
  simp [neg, Cube.models, Clause.models, compl]

/-- The negation of a cube -/
def Cube.neg {n} (δ : Cube n) : Clause n :=
  δ.map Literal.negate

lemma Cube.models_neg {n} {δ : Cube n} : δ.neg.models = δ.modelsᶜ := by
  simp [neg, Cube.models, Clause.models, compl]

/-! ## CNF -/

/-- A CNF-formula is a conjunction of clauses. -/
structure CNF n where
  /-- Wheter the CNF formula contains the empty clause. -/
  containsEmpty : Bool
  /-- The literals that appear as unit clauses. -/
  unitClauses : Cube n
  /-- The clauses containing at least two literals. -/
  properClauses : List (Clause n)
  properClauses_prop : ∀ γ ∈ properClauses, 2 ≤ γ.length

attribute [grind →] CNF.properClauses_prop

namespace CNF

def clauses {n} (φ : CNF n) : List (Clause n) :=
  if φ.containsEmpty then
    [] :: φ.unitClauses.map ([·]) ++ φ.properClauses
  else
    φ.unitClauses.map ([·]) ++ φ.properClauses

@[simp, grind =]
lemma empty_mem_clauses_iff {n} {φ : CNF n} : [] ∈ φ.clauses ↔ φ.containsEmpty := by
  grind [clauses]

def models {n} (φ : CNF n) : Models n :=
  { M | ∀ γ ∈ φ.clauses, M ∈ γ.models }

@[simp, grind =]
lemma mem_models {n} (φ : CNF n) {M} : M ∈ φ.models ↔ ∀ γ ∈ φ.clauses, M ∈ γ.models := by
  simp [models]

def empty {n} : CNF n where
  containsEmpty := false
  unitClauses := []
  properClauses := []
  properClauses_prop := by grind only [← List.not_mem_nil]

@[simp, grind =]
lemma clauses_empty {n} : (@empty n).clauses = [] := by
  grind only [empty, clauses, = List.map_nil]

@[simp, grind =]
lemma models_empty {n} : CNF.models (empty : CNF n) = Set.univ := by
  grind only [models, !clauses_empty, Set.ofPred_true, List.not_mem_nil]

def insert {n} (φ : CNF n) : Clause n → CNF n
  | [] => { φ with containsEmpty := true }
  | [l] => {φ with unitClauses := l ::  φ.unitClauses }
  | l1 :: l2 :: ls => {φ with
      properClauses := (l1 :: l2 :: ls) :: φ.properClauses
      properClauses_prop := by grind
    }

@[simp, grind =]
lemma mem_clauses_insert {n} {φ : CNF n} {γ γ'} :
    γ ∈ (φ.insert γ').clauses ↔ γ = γ' ∨ γ ∈ φ.clauses := by
  simp only [clauses, List.cons_append]
  fun_cases insert <;> grind

@[simp, grind =]
lemma models_insert {n} (φ : CNF n) {γ} : CNF.models (φ.insert γ) = γ.models ∩ φ.models := by
  grind only [= mem_models, = Set.mem_inter_iff, = mem_clauses_insert]

def ofClauses {n} (φs : List (Clause n)) : CNF n :=
  let res := φs.partition fun γ ↦ γ.length ≤ 1
  ⟨res.fst.contains [], res.fst.flatten, res.snd, by grind⟩

@[simp, grind =]
lemma mem_clauses_ofClauses {n φs} {γ : Clause n} : γ ∈ (ofClauses φs).clauses ↔ γ ∈ φs := by
  simp [ofClauses, clauses]
  split
  · sorry
  · sorry

@[simp, grind =]
lemma mem_models_ofClauses {n φs} {M : Model n} :
    M ∈ (ofClauses φs).models ↔ ∀ γ ∈ φs, M ∈ γ.models := by
  grind only [mem_models, mem_clauses_ofClauses]

def and {n} (φ ψ : CNF n) : CNF n where
  containsEmpty := φ.containsEmpty || ψ.containsEmpty
  unitClauses := φ.unitClauses ++ ψ.unitClauses
  properClauses := φ.properClauses ++ ψ.properClauses
  properClauses_prop := by grind only [= List.mem_append, → properClauses_prop]

@[simp, grind =]
lemma mem_clauses_and {n} {φ ψ : CNF n} {γ} :
    γ ∈ (φ.and ψ).clauses ↔ γ ∈ φ.clauses ∨ γ ∈ ψ.clauses := by
  grind [clauses, and]

@[simp, grind =]
lemma models_and {n} (φ ψ : CNF n) : (φ.and ψ).models = φ.models ∩ ψ.models := by
  grind only [= mem_models, = Set.mem_inter_iff, = mem_clauses_and]

lemma models_eq_of_containsEmpty {n} (φ : CNF n) (h : φ.containsEmpty) : φ.models = ∅ := by
  sorry

def map {n} (φ : CNF n) (f : Clause n → Clause n) : CNF n :=
  ofClauses <| φ.clauses.map f

-- TODO : optimize
def vars {n} (φ : CNF n) : VarSet n :=
  φ.clauses.foldr (fun γ V ↦ V ∪ γ.vars) ∅

@[simp]
lemma mem_vars {n} (φ : CNF n) {i} : i ∈ φ.vars ↔ ∃ γ ∈ φ.clauses, i ∈ γ.vars := by
  induction h : φ.clauses with
  | nil => grind only [vars, List.foldr_nil, VarSet.mem_empty, List.not_mem_nil]
  | cons γ φ ih =>
    sorry --grind only [vars, Clause.mem_vars, List.foldr_cons, VarSet.mem_union, List.mem_cons]

/-@[simp]
lemma vars_cons {n γ} {φ : CNF n} : CNF.vars (γ :: φ) = γ.vars ∪ φ.vars := by
  ext i
  simp only [mem_vars, List.mem_cons, Clause.mem_vars, exists_eq_or_imp, VarSet.mem_union]-/

@[simp]
lemma forall_iff_subset_models {n} {φ : CNF n} {Ms} :
    (∀ γ ∈ φ.clauses, Ms ⊆ γ.models) ↔ Ms ⊆ φ.models := by
  grind only [Set.subset_def, Clause.mem_models, models, Set.mem_ofPred_eq]

lemma models_equiv_right {n} {φ : CNF n} {M M' : Model n} :
    (∀ i ∈ vars φ, M i = M' i) → M ∈ models φ → M' ∈ models φ := by
  simp [Literal.mem_models]
  grind

end CNF

/-! ## DNF -/

/-- A DNF-formula is a conjunction of cubes. -/
abbrev DNF n := List (Cube n)

def DNF.models {n} (φ : DNF n) : Models n :=
  { M |  ∃ δ ∈ φ, M ∈ δ.models }

@[simp]
lemma DNF.mem_models {n} (φ : DNF n) {M} : M ∈ φ.models ↔ ∃ δ ∈ φ, M ∈ δ.models := by
  simp [models]

@[simp]
lemma DNF.exists_iff_models_subset {n} {φ : DNF n} {Ms} :
    (∀ δ ∈ φ, δ.models ⊆ Ms) ↔ φ.models ⊆ Ms := by
  grind only [Set.subset_def, Cube.mem_models, models, Set.mem_ofPred_eq]
