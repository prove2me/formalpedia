-- Prove2me | Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation
-- name    : MixedPB_Preallocation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:31.683875+00:00
-- url     : https://prove2.me/theorems/c05baebe-2222-52ea-93c6-fd90cd6b7410
-- title:
--   Pre-allocation payments and max-min rebalancing
-- statement:
--   Definition 7: admissible payments followed by a nonnegative budget profile of total `alpha B` maximizing the minimum total voter endowment.
-- source:
--   arXiv:2606.23320v2, Definition 7, PDF p. 7

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

noncomputable section

namespace MixedPB

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def PaymentFeasible (I : Instance n P) (P₀ : Finset P) (π : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i ≤ costSet I P₀

def BudgetProfile (I : Instance n P) (α : ℝ) (b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∑ i, b i = α * I.budget

/-- `L` is the minimum total endowment of a nonempty finite voter set. -/
def IsMinimumEndowment (π b : Fin n → ℝ) (L : ℝ) : Prop :=
  (∀ i, L ≤ π i + b i) ∧ ∃ i, π i + b i = L

/-- Definition 7's rebalancing step: `b` maximizes the minimum total endowment among
all nonnegative budget profiles of total `α B`. -/
def IsRebalanced (I : Instance n P) (α : ℝ) (π b : Fin n → ℝ) : Prop :=
  BudgetProfile I α b ∧
    ∃ L, IsMinimumEndowment π b L ∧
      ∀ b' L', BudgetProfile I α b' → IsMinimumEndowment π b' L' → L' ≤ L

def IsPreallocationProfile (I : Instance n P) (P₀ : Finset P) (α : ℝ)
    (π b : Fin n → ℝ) : Prop :=
  0 ≤ α ∧ PaymentFeasible I P₀ π ∧ IsRebalanced I α π b

abbrev Preallocation := @IsPreallocationProfile

end MixedPB


