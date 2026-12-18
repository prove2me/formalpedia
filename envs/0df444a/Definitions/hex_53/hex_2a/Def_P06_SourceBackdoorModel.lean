-- Prove2me | Definitions.hex_53.hex_2a.Def_P06_SourceBackdoorModel
-- name    : P06_SourceBackdoorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T08:43:58.413153+00:00
-- url     : https://prove2.me/theorems/532aca94-7ede-5e23-af9d-cb1f46033844
-- title:
--   Source-preserving residual CNF and triple-conflict hyperedges
-- statement:
--   A finite family of clauses is indexed by source positions, so equal clauses with different indices remain distinct. A partial assignment on B deletes a clause when any B-literal is satisfied and otherwise removes B-variables. The occurrence indices of each variable and the conflict hyperedge of three source clauses are defined explicitly.
-- source:
--   P06 research archive, 2026-12-01, source-preserving strong two-occurrence backdoor characterization; no originality claim.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.Basic

namespace SourcePreserving

abbrev Literal (α : Type) := α × Bool
def uniformSigns {α : Type} (L : Finset (Literal α)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2
def restrictedLiterals {α : Type} [DecidableEq α]
    (B : Finset α) (L : Finset (Literal α)) : Finset (Literal α) :=
  L.filter fun l => l.1 ∈ B
def conflictWitness {α : Type} [DecidableEq α]
    (B : Finset α) (L : Finset (Literal α)) : Prop :=
  ∃ x ∈ B, (x, false) ∈ L ∧ (x, true) ∈ L
def survives {α : Type} [DecidableEq α]
    (B : Finset α) (ρ : α → Bool) (C : Finset (Literal α)) : Prop :=
  ∀ l ∈ C, l.1 ∈ B → ρ l.1 ≠ l.2
def tripleEdgeHit {α : Type} [DecidableEq α]
    (B : Finset α) (x : α) (C₁ C₂ C₃ : Finset (Literal α)) : Prop :=
  x ∈ B ∨ conflictWitness B (C₁ ∪ C₂ ∪ C₃)
def nonXliterals {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset (Literal α) :=
  L.filter fun l => l.1 ≠ x
def positiveLiterals {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset (Literal α) :=
  (nonXliterals x L).filter fun l => l.2 = true
def negativeLiterals {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset (Literal α) :=
  (nonXliterals x L).filter fun l => l.2 ≠ true
def conflictVariables {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset α :=
  (L.image Prod.fst).filter fun y =>
    y ≠ x ∧ (y, false) ∈ L ∧ (y, true) ∈ L
def containsVariable {α : Type} [DecidableEq α]
    (x : α) (C : Finset (Literal α)) : Prop :=
  ∃ s : Bool, (x, s) ∈ C
def sourceEdge {α : Type} [DecidableEq α]
    (x : α) (L : Finset (Literal α)) : Finset α :=
  insert x (conflictVariables x L)
def sourceEdgeHit {α : Type} [DecidableEq α]
    (B : Finset α) (x : α) (L : Finset (Literal α)) : Prop :=
  ∃ y ∈ sourceEdge x L, y ∈ B
def noTripleResidual {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ x i j k, i ≠ j → j ≠ k → i ≠ k →
    x ∉ B → containsVariable x (C i) →
    containsVariable x (C j) → containsVariable x (C k) →
    ¬ ∃ ρ : α → Bool,
      survives B ρ (C i) ∧ survives B ρ (C j) ∧ survives B ρ (C k)
noncomputable def residualOccurrenceIndices {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (ρ : α → Bool) (x : α)
    (C : Fin n → Finset (Literal α)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    x ∉ B ∧ containsVariable x (C i) ∧ survives B ρ (C i)
def strongDoubleOccurrence {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ ρ x, (residualOccurrenceIndices B ρ x C).card ≤ 2
def hitsEverySourceEdge {α : Type} [DecidableEq α] {n : Nat}
    (B : Finset α) (C : Fin n → Finset (Literal α)) : Prop :=
  ∀ x i j k, i ≠ j → j ≠ k → i ≠ k →
    containsVariable x (C i) → containsVariable x (C j) →
    containsVariable x (C k) →
    sourceEdgeHit B x (C i ∪ C j ∪ C k)

end SourcePreserving


