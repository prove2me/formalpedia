-- Prove2me | Definitions.hex_44.hex_93.Def_P06_TwoSatPathFirstFailureIPSClaim
-- name    : P06_TwoSatPathFirstFailureIPSClaim
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T14:39:17.641859+00:00
-- url     : https://prove2.me/theorems/4493f0f5-dc9d-53c6-be04-bead9d6f3bb7
-- title:
--   Finite 2-CNF paths and first-failure source certificate
-- statement:
--   Finite 2-CNF implication graph and source-polynomial model with exact unit/binary source-clause edge shape; finite nonempty walk and source-slot placeholder definitions; duplicated clauses remain distinct List positions. The proof module derives SCC completeness, path telescoping, the exact source identity, and the term-count bound.
-- source:
--   Independent 2-CNF special case of candidate P06:v3:20261217T221545Z:01; this package is not the incidence-treewidth DP theorem.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

noncomputable section

/-! Finite 2-CNF implication-graph and source-polynomial model. The
completeness and IPS arguments are proved in the separate solution module. -/
namespace TwoSatImplicationPaths

open scoped Classical

abbrev Literal (n : Nat) := Fin n × Bool
/-- A list keeps duplicate clause occurrences instead of quotienting them away. -/
abbrev Formula (n : Nat) := List (Finset (Literal n))

def opposite {n : Nat} (l : Literal n) : Literal n := (l.1, !l.2)

def positive {n : Nat} (v : Fin n) : Literal n := (v, true)
def negative {n : Nat} (v : Fin n) : Literal n := (v, false)

theorem opposite_involutive {n : Nat} (l : Literal n) : opposite (opposite l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

/-- A genuine clause-induced implication: unit clauses give `¬t → t`;
binary clauses `{¬s,t}` give `s → t`. The clause equality is essential:
mere simultaneous occurrence of the two literals would create spurious
implications when one required literal is absent. -/
def ImpEdge {n : Nat} (F : Formula n) (s t : Literal n) : Prop :=
  ∃ c ∈ F, (c = {t} ∧ s = opposite t) ∨ c = {opposite s, t}

/-- Directed paths include zero-length paths. -/
inductive ImpPath {n : Nat} (F : Formula n) : Literal n → Literal n → Prop where
  | refl (s : Literal n) : ImpPath F s s
  | edge {s t : Literal n} : ImpEdge F s t → ImpPath F s t
  | trans {s t u : Literal n} : ImpPath F s t → ImpPath F t u → ImpPath F s u

/-- Unit clauses contribute the edge `¬t → t`. -/
theorem unit_clause_edge {n : Nat} {F : Formula n}
    {t : Literal n} (hc : {t} ∈ F) :
    ImpEdge F (opposite t) t := by
  exact ⟨{t}, hc, Or.inl ⟨rfl, rfl⟩⟩

/-- A binary clause containing distinct literals `a,b` contributes the
complementary implication pair `¬a → b` and `¬b → a`. -/
theorem binary_clause_edges {n : Nat} {F : Formula n}
    {a b : Literal n} (hc : {a, b} ∈ F) :
    ImpEdge F (opposite a) b ∧ ImpEdge F (opposite b) a := by
  constructor
  · exact ⟨{a, b}, hc, Or.inr (by
      ext l
      simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc])⟩
  · exact ⟨{a, b}, hc, Or.inr (by
      ext l
      simp [opposite, opposite_involutive, or_comm, or_left_comm, or_assoc])⟩


def HasContradictorySCC {n : Nat} (F : Formula n) : Prop :=
  ∃ v : Fin n, ImpPath F (positive v) (negative v) ∧
    ImpPath F (negative v) (positive v)

def IsSatisfying {n : Nat} (F : Formula n) (a : Fin n → Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2
/-- The finite set of literals reachable from one starting literal. -/
noncomputable def reachSet {n : Nat} (F : Formula n) (start : Literal n) :
    Finset (Literal n) :=
  Finset.univ.filter fun l => ImpPath F start l

theorem mem_reachSet {n : Nat} (F : Formula n) (start l : Literal n) :
    l ∈ reachSet F start ↔ ImpPath F start l := by
  simp [reachSet]

def SetConsistent {n : Nat} (S : Finset (Literal n)) : Prop :=
  ∀ l, l ∈ S → opposite l ∉ S

def PathClosed {n : Nat} (F : Formula n) (S : Finset (Literal n)) : Prop :=
  ∀ ⦃s t⦄, s ∈ S → ImpPath F s t → t ∈ S

def Complete {n : Nat} (S : Finset (Literal n)) : Prop :=
  ∀ v : Fin n, positive v ∈ S ∨ negative v ∈ S

def Good {n : Nat} (F : Formula n) (S : Finset (Literal n)) : Prop :=
  SetConsistent S ∧ PathClosed F S

/-- If neither polarity is already chosen, extend by the reachable closure
of a consistent polarity. -/
noncomputable def extendAt {n : Nat} (F : Formula n)
    (S : Finset (Literal n)) (v : Fin n) : Finset (Literal n) :=
  if positive v ∈ S then S
  else if negative v ∈ S then S
  else if SetConsistent (reachSet F (positive v)) then
    S ∪ reachSet F (positive v)
  else S ∪ reachSet F (negative v)

/-- Extend all variables, choosing either polarity while preserving a
consistent implication-closed literal set. -/
noncomputable def build {n : Nat} (F : Formula n) : List (Fin n) → Finset (Literal n)
  | [] => ∅
  | v :: rest => extendAt F (build F rest) v

abbrev SourcePoly (n : Nat) := MvPolynomial (Fin n) (ZMod 2)

theorem sourcePoly_two_zero {n : Nat} : (2 : SourcePoly n) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  change MvPolynomial.C (2 : ZMod 2) = 0
  rw [h]
  simp

theorem sourcePoly_one_add_one {n : Nat} :
    (1 : SourcePoly n) + 1 = 0 := by
  calc
    (1 : SourcePoly n) + 1 = (2 : SourcePoly n) := by norm_num
    _ = 0 := sourcePoly_two_zero

def literalPolynomial {n : Nat} (l : Literal n) : SourcePoly n :=
  if l.2 then MvPolynomial.X l.1 else 1 + MvPolynomial.X l.1

def clauseSourcePolynomial {n : Nat} (c : Finset (Literal n)) : SourcePoly n :=
  ∏ l ∈ c, (1 + literalPolynomial l)

def edgeDefect {n : Nat} (p q : SourcePoly n) : SourcePoly n :=
  p * (1 + q)

def booleanSourcePolynomial {n : Nat} (v : Fin n) : SourcePoly n :=
  (MvPolynomial.X v)^2 + MvPolynomial.X v

theorem literalPolynomial_opposite {n : Nat} (l : Literal n) :
    literalPolynomial (opposite l) = 1 + literalPolynomial l := by
  rcases l with ⟨v, b⟩
  cases b
  · simp [literalPolynomial, opposite]
    calc
      MvPolynomial.X v = (1 : SourcePoly n) + 1 + MvPolynomial.X v := by
        rw [sourcePoly_one_add_one]
        simp
      _ = (1 : SourcePoly n) + (1 + MvPolynomial.X v) := by ring
  · simp [literalPolynomial, opposite]

theorem literalPolynomial_defect_is_boolean {n : Nat} (l : Literal n) :
    edgeDefect (literalPolynomial l) (literalPolynomial l) =
      booleanSourcePolynomial l.1 := by
  rcases l with ⟨v, b⟩
  cases b
  · have hcomp : (1 : SourcePoly n) +
      (1 + MvPolynomial.X v) = MvPolynomial.X v := by
      calc
        (1 : SourcePoly n) + (1 + MvPolynomial.X v) =
            ((1 : SourcePoly n) + 1) + MvPolynomial.X v := by ring
        _ = MvPolynomial.X v := by rw [sourcePoly_one_add_one]; simp
    simp [edgeDefect, literalPolynomial, booleanSourcePolynomial, hcomp]
    ring
  · simp [edgeDefect, literalPolynomial, booleanSourcePolynomial]
    ring

theorem edgeDefect_midpoint {n : Nat} (p q r : SourcePoly n) :
    edgeDefect p r =
      (1 + r) * edgeDefect p q + p * edgeDefect q r := by
  simp [edgeDefect]
  ring_nf
  rw [sourcePoly_two_zero]
  ring

theorem edgeDefect_complementary_sum {n : Nat} (p : SourcePoly n) :
    edgeDefect p (1 + p) + edgeDefect (1 + p) p = 1 := by
  simp [edgeDefect]
  ring_nf
  have htwo : (2 : SourcePoly n) = 0 := sourcePoly_two_zero
  have hfour : (4 : SourcePoly n) = 0 := by
    have h : (4 : ZMod 2) = 0 := by decide
    change MvPolynomial.C (4 : ZMod 2) = 0
    rw [h]
    simp
  rw [htwo, hfour]
  ring

theorem clauseSource_singleton {n : Nat} (l : Literal n) :
    clauseSourcePolynomial ({l} : Finset (Literal n)) =
      1 + literalPolynomial l := by
  simp [clauseSourcePolynomial]

theorem clauseSource_pair {n : Nat} {a b : Literal n} (hab : a ≠ b) :
    clauseSourcePolynomial ({a, b} : Finset (Literal n)) =
      (1 + literalPolynomial a) * (1 + literalPolynomial b) := by
  simp [clauseSourcePolynomial, hab]

noncomputable def sourceSlotOfMem {α : Type} (xs : List α) {a : α}
    (ha : a ∈ xs) : Fin xs.length :=
  Classical.choose (show ∃ i : Fin xs.length, xs.get i = a by
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hget⟩
    exact ⟨⟨i, hi⟩, by simpa using hget⟩)

theorem sourceSlotOfMem_spec {α : Type} (xs : List α) {a : α}
    (ha : a ∈ xs) : xs.get (sourceSlotOfMem xs ha) = a :=
  Classical.choose_spec (show ∃ i : Fin xs.length, xs.get i = a by
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hget⟩
    exact ⟨⟨i, hi⟩, by simpa using hget⟩)

inductive SourceGenerator (n m : Nat)
  | clause : Fin m → SourceGenerator n m
  | boolean : Fin n → SourceGenerator n m
deriving DecidableEq

abbrev SourceTerm (n m : Nat) := SourceGenerator n m × SourcePoly n

def sourceGeneratorPolynomial {n : Nat} (F : Formula n)
    (g : SourceGenerator n F.length) : SourcePoly n :=
  match g with
  | .clause j => clauseSourcePolynomial (F.get j)
  | .boolean v => booleanSourcePolynomial v

def sourceTermsValue {n : Nat} (F : Formula n)
    (terms : List (SourceTerm n F.length)) : SourcePoly n :=
  (terms.map fun term => term.2 * sourceGeneratorPolynomial F term.1).sum

def scaleSourceTerms {n m : Nat} (a : SourcePoly n)
    (terms : List (SourceTerm n m)) : List (SourceTerm n m) :=
  terms.map fun term => (term.1, a * term.2)

noncomputable def valuation {n : Nat} (S : Finset (Literal n)) (v : Fin n) : Bool :=
  if positive v ∈ S then true else false

end TwoSatImplicationPaths


/-- Recursive prefix-weighted sum of edge violations. For a path-value list
`p₀ :: p₁ :: ...`, the first term is `p₀(1-p₁)` and every later suffix is
weighted by its preceding prefix. -/
def firstFailureSum {R : Type*} [CommRing R] : List R → R
  | [] => 0
  | x :: tail =>
      match tail with
      | [] => 0
      | y :: _ => x * (1 - y) + x * firstFailureSum tail


noncomputable section

namespace TwoSatImplicationPaths

/-- A nonempty finite walk whose every step is a genuine clause-derived
implication edge. Repeated source clauses are still represented by their
individual `Fin F.length` slots in the generated terms. -/
inductive FailureWalk {n : Nat} {F : Formula n} : Literal n → Literal n → Type where
  | edge {s t : Literal n} : ImpEdge F s t → FailureWalk (F := F) s t
  | cons {s t u : Literal n} :
      ImpEdge F s t → FailureWalk (F := F) t u → FailureWalk (F := F) s u

def appendFailureWalk {n : Nat} {F : Formula n} {s m t : Literal n}
    (p : FailureWalk (F := F) s m) (q : FailureWalk (F := F) m t) :
    FailureWalk (F := F) s t :=
  match p with
  | .edge h => .cons h q
  | .cons h rest => .cons h (appendFailureWalk rest q)


def walkVertices {n : Nat} {F : Formula n} {s t : Literal n} :
    FailureWalk (F := F) s t → List (Literal n)
  | .edge _ => [s, t]
  | .cons _ rest => s :: walkVertices rest

def walkProduct {n : Nat} {F : Formula n} {s t : Literal n} :
    FailureWalk (F := F) s t → SourcePoly n
  | .edge _ => literalPolynomial s * literalPolynomial t
  | .cons _ rest => literalPolynomial s * walkProduct rest

def walkInteriorProduct {n : Nat} {F : Formula n} {s t : Literal n} :
    FailureWalk (F := F) s t → SourcePoly n
  | .edge _ => 1
  | .cons (t := mid) _ rest =>
      literalPolynomial mid * walkInteriorProduct rest


theorem sourcePoly_add_self {n : Nat} (p : SourcePoly n) : p + p = 0 := by
  calc
    p + p = (2 : SourcePoly n) * p := by ring
    _ = 0 := by rw [sourcePoly_two_zero]; simp

theorem sourcePoly_one_add_eq_sub {n : Nat} (p : SourcePoly n) :
    1 + p = 1 - p := by
  have hneg : -p = p := by
    have hadd := sourcePoly_add_self p
    exact (eq_neg_of_add_eq_zero_right hadd).symm
  calc
    1 + p = 1 + (-p) := congrArg (fun x => 1 + x) hneg.symm
    _ = 1 - p := by rw [sub_eq_add_neg]

theorem sourcePoly_one_add_one_add {n : Nat} (p : SourcePoly n) :
    1 + (1 + p) = p := by
  calc
    1 + (1 + p) = (1 + 1) + p := by ring
    _ = p := by rw [sourcePoly_one_add_one]; simp

/-- A clause-source representation of one genuine implication violation.
For a unit edge, use the unit falsifier itself plus its Boolean axiom slot:
the bare edge defect is its square, not the unit falsifier. -/
noncomputable def edgeFirstFailureTerms {n : Nat} {F : Formula n}
    {s t : Literal n} (h : ImpEdge F s t) : List (SourceTerm n F.length) :=
  let c : Finset (Literal n) := Classical.choose h
  let hc : c ∈ F := (Classical.choose_spec h).1
  let j : Fin F.length := sourceSlotOfMem F hc
  if t = opposite s then
    [(.clause j, 1), (.boolean s.1, 1)]
  else
    [(.clause j, 1)]

noncomputable def walkFirstFailureTerms {n : Nat} {F : Formula n} {s t : Literal n} :
    FailureWalk (F := F) s t → List (SourceTerm n F.length)
  | .edge h => edgeFirstFailureTerms h
  | .cons (s := s) h rest =>
      edgeFirstFailureTerms h ++
        scaleSourceTerms (literalPolynomial s) (walkFirstFailureTerms rest)


/-- Actual source-generator placeholders. Clause generators are indexed by
`Fin F.length`; Boolean generators are the Boolean-slot axioms. -/
abbrev SourcePlaceholderPoly (n m : Nat) :=
  MvPolynomial (SourceGenerator n m) (SourcePoly n)

def sourcePlaceholderPolynomial {n m : Nat}
    (terms : List (SourceTerm n m)) : SourcePlaceholderPoly n m :=
  (terms.map fun term => MvPolynomial.C term.2 * MvPolynomial.X term.1).sum

/-- Terms for both finite paths and one Boolean slot cancelling their endpoint
products. Clause terms are actual source occurrences, never merely
co-occurring literals. -/
noncomputable def twoPathFirstFailureTerms {n : Nat} {F : Formula n} (v : Fin n)
    (p : FailureWalk (F := F) (positive v) (negative v))
    (q : FailureWalk (F := F) (negative v) (positive v)) :
    List (SourceTerm n F.length) :=
  walkFirstFailureTerms p ++ walkFirstFailureTerms q ++
    [(.boolean v, walkInteriorProduct p + walkInteriorProduct q)]

/-- Number of actual implication edges represented by a nonempty walk. -/
def walkEdgeCount {n : Nat} {F : Formula n} {s t : Literal n} :
    FailureWalk (F := F) s t → Nat
  | .edge _ => 1
  | .cons _ rest => walkEdgeCount rest + 1


end TwoSatImplicationPaths

def P06_TwoSatPathFirstFailureIPSClaim : Prop :=
  ∀ {n : Nat} (F : TwoSatImplicationPaths.Formula n),
    (∀ c ∈ F, c.card ≤ 2) →
    (∀ c ∈ F, c.Nonempty) →
    (¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) →
    ∃ v : Fin n,
      ∃ p : TwoSatImplicationPaths.FailureWalk (F := F)
        (TwoSatImplicationPaths.positive v) (TwoSatImplicationPaths.negative v),
      ∃ q : TwoSatImplicationPaths.FailureWalk (F := F)
        (TwoSatImplicationPaths.negative v) (TwoSatImplicationPaths.positive v),
        MvPolynomial.aeval (TwoSatImplicationPaths.sourceGeneratorPolynomial F)
            (TwoSatImplicationPaths.sourcePlaceholderPolynomial
              (TwoSatImplicationPaths.twoPathFirstFailureTerms v p q)) = 1 ∧
          MvPolynomial.aeval
            (fun _ : TwoSatImplicationPaths.SourceGenerator n F.length =>
              (0 : TwoSatImplicationPaths.SourcePoly n))
            (TwoSatImplicationPaths.sourcePlaceholderPolynomial
              (TwoSatImplicationPaths.twoPathFirstFailureTerms v p q)) = 0 ∧
        (TwoSatImplicationPaths.twoPathFirstFailureTerms v p q).length ≤
          2 * (TwoSatImplicationPaths.walkEdgeCount p +
            TwoSatImplicationPaths.walkEdgeCount q) + 1

end


