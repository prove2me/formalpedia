-- Prove2me | Definitions.hex_65.hex_b1.Def_MixedPB_Monotone
-- name    : MixedPB_Monotone
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:12.004312+00:00
-- url     : https://prove2.me/theorems/65b11e93-e9d7-5bec-82a7-df2db8f18de7
-- title:
--   Monotone properties and alpha-budget evaluation
-- statement:
--   Definition 6, with the instance budget scaled to `alpha B` and the outcome unrestricted by feasibility at that scaled budget.
-- source:
--   arXiv:2606.23320v2, Definition 6, PDF p. 5

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- The instance `(B', P, A, c)`: the same voters, approvals and costs with budget `B'`. -/
def Instance.withBudget (I : Instance n P) (B' : ℝ) (hB' : 0 < B') : Instance n P :=
  { I with budget := B', budget_pos := hB' }

/-- Definition 6: a property of an outcome for an instance with project set `P`. -/
abbrev OutcomeProperty (n : ℕ) (P : Type*) [Fintype P] [DecidableEq P] :=
  Instance n P → Finset P → Prop

/-- Definition 6's monotonicity condition. -/
def IsMonotoneProperty (X : OutcomeProperty n P) : Prop :=
  ∀ I S T, S ⊆ T → X I S → X I T

/-- Definition 6: for `α > 0`, `P*` satisfies `α`-budget `X` for `I = (B, P, A, c)` when it
satisfies `X` for the instance `(αB, P, A, c)`. -/
def SatisfiesAlphaBudget (X : OutcomeProperty n P) (I : Instance n P)
    (α : ℝ) (hα : 0 < α) (S : Finset P) : Prop :=
  X (I.withBudget (α * I.budget) (mul_pos hα I.budget_pos)) S

abbrev Monotone := @IsMonotoneProperty

end MixedPB


