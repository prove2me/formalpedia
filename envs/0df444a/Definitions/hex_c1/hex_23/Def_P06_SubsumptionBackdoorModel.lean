-- Prove2me | Definitions.hex_c1.hex_23.Def_P06_SubsumptionBackdoorModel
-- name    : P06_SubsumptionBackdoorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:13:56.424107+00:00
-- url     : https://prove2.me/theorems/c1239a0a-618e-57a7-8084-2ab3f548d0eb
-- title:
--   Subsumption-minimal residual CNF and a five-variable backdoor gadget
-- statement:
--   A CNF is a finite set of finite literal sets. Under an assignment to B, satisfied clauses are deleted, assigned literals are removed from the others, equal residual clauses are deduplicated, and every strict superset of another residual clause is discarded. No unit propagation is performed. A strong two-occurrence backdoor leaves at most two distinct residual clauses containing each remaining variable under every B-assignment.
-- source:
--   P06 research archive, strong two-occurrence backdoors with subsumption; no originality claim.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

namespace SubsumptionReduction

abbrev Lit (α : Type) := α × Bool
abbrev Clause (α : Type) := Finset (Lit α)
abbrev CNF (α : Type) := Finset (Clause α)
def formulaVariables {α : Type} [DecidableEq α] (G : CNF α) : Finset α :=
  G.biUnion fun C => C.image Prod.fst
def assignedVars {α : Type} [DecidableEq α] (G : CNF α) : Finset (Sum α (Fin 5)) :=
  (formulaVariables G).image Sum.inl
def liftLit {α : Type} (l : Lit α) : Lit (Sum α (Fin 5)) := (Sum.inl l.1, l.2)
def liftClause {α : Type} [DecidableEq α] (C : Clause α) : Clause (Sum α (Fin 5)) :=
  C.image liftLit
def liftCNF {α : Type} [DecidableEq α] (G : CNF α) : CNF (Sum α (Fin 5)) :=
  G.image liftClause
def freshVar {α : Type} (i : Fin 5) : Sum α (Fin 5) := Sum.inr i
def posLit {α : Type} (v : α) : Lit α := (v, true)
def negLit {α : Type} (v : α) : Lit α := (v, false)
def gadget {α : Type} [DecidableEq α] : CNF (Sum α (Fin 5)) := by
  let x := freshVar (α := α) (0 : Fin 5)
  let u := freshVar (α := α) (1 : Fin 5)
  let v := freshVar (α := α) (2 : Fin 5)
  let w := freshVar (α := α) (3 : Fin 5)
  let z := freshVar (α := α) (4 : Fin 5)
  exact {({posLit x, posLit u} : Clause (Sum α (Fin 5))),
    ({posLit x, posLit v} : Clause (Sum α (Fin 5))),
    ({posLit x, posLit w} : Clause (Sum α (Fin 5))),
    ({posLit z} : Clause (Sum α (Fin 5))),
    ({negLit z} : Clause (Sum α (Fin 5)))}
def reductionFormula {α : Type} [DecidableEq α] (G : CNF α) : CNF (Sum α (Fin 5)) :=
  liftCNF G ∪ gadget
def clauseSatisfied {α : Type} [DecidableEq α]
    (B : Finset α) (ρ : α → Bool) (C : Clause α) : Prop :=
  ∃ l ∈ C, l.1 ∈ B ∧ ρ l.1 = l.2
def residualClause {α : Type} [DecidableEq α]
    (B : Finset α) (C : Clause α) : Clause α :=
  C.filter fun l => l.1 ∉ B
noncomputable def residualCNF {α : Type} [DecidableEq α]
    (B : Finset α) (ρ : α → Bool) (F : CNF α) : CNF α := by
  classical
  exact (F.filter fun C => ¬ clauseSatisfied B ρ C).image (residualClause B)
noncomputable def subsetMinimalCNF {α : Type} [DecidableEq α] (R : CNF α) : CNF α := by
  classical
  exact R.filter fun C => ∀ D ∈ R, D ⊆ C → D = C
def variableOccurs {α : Type} [DecidableEq α] (x : α) (C : Clause α) : Prop :=
  ∃ s : Bool, (x, s) ∈ C
noncomputable def occurrenceClauses {α : Type} [DecidableEq α] (x : α) (F : CNF α) : Finset (Clause α) := by
  classical
  exact F.filter fun C => variableOccurs x C
def doubleOccurrence {α : Type} [DecidableEq α] (F : CNF α) : Prop :=
  ∀ x, (occurrenceClauses x F).card ≤ 2
def satisfiesCNF {α : Type} [DecidableEq α]
    (ρ : α → Bool) (G : CNF α) : Prop :=
  ∀ C ∈ G, ∃ l ∈ C, ρ l.1 = l.2
def verifiesGivenBackdoor {α : Type} [DecidableEq α]
    (B : Finset α) (F : CNF α) : Prop :=
  ∀ ρ : α → Bool,
    doubleOccurrence (subsetMinimalCNF (residualCNF B ρ F))
def verifiesCandidate {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) : Prop :=
  verifiesGivenBackdoor (assignedVars G) (reductionFormula G)
def widthAtMostThree {α : Type} [DecidableEq α] (F : CNF α) : Prop :=
  ∀ C ∈ F, C.card ≤ 3
def threeOccurrenceWitness {α : Type} [DecidableEq α] (F : CNF α) : Prop :=
  ∃ x C₁ C₂ C₃,
    C₁ ∈ F ∧ C₂ ∈ F ∧ C₃ ∈ F ∧
    variableOccurs x C₁ ∧ variableOccurs x C₂ ∧ variableOccurs x C₃ ∧
    C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃
def badCertificateGivenBackdoor {α : Type} [DecidableEq α]
    (B : Finset α) (F : CNF α) : Prop :=
  ∃ ρ : α → Bool,
    threeOccurrenceWitness (subsetMinimalCNF (residualCNF B ρ F))
def badVerificationCertificate {α : Type} [Fintype α] [DecidableEq α]
    (G : CNF α) : Prop :=
  badCertificateGivenBackdoor (assignedVars G) (reductionFormula G)

end SubsumptionReduction


