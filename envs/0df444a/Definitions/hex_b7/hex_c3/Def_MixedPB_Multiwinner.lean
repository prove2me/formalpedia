-- Prove2me | Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
-- name    : MixedPB_Multiwinner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:01.306839+00:00
-- url     : https://prove2.me/theorems/b7c3aafb-be29-5de1-bfcd-e7c51dd9d4f3
-- title:
--   Multiwinner instances and EJR+
-- statement:
--   Unit-cost PB instances with integer budgets and Definition 10's floor-based EJR+, read over nonempty groups.
-- source:
--   arXiv:2606.23320v2, Section 7.1 and Definition 10, PDF p. 17

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def IsMultiwinnerInstance (I : Instance n P) : Prop :=
  (∀ p, I.cost p = 1) ∧ ∃ Bn : ℕ, I.budget = Bn

/-- Section 7.1: in a multiwinner setting every rule budget is an integer. -/
def IntegerBudgets (budgets : List ℝ) : Prop :=
  ∀ B ∈ budgets, ∃ k : ℕ, B = k

/-- Definition 10, with a real floor and nonempty groups. -/
def MultiwinnerEJRPlus (I : Instance n P) (α : ℝ) (Pstar : Finset P) : Prop :=
  ∀ (N' : Finset (Fin n)), N'.Nonempty →
    ∀ p ∈ commonApproved I N' \ Pstar,
      ∃ i ∈ N',
        Int.floor (α * (N'.card : ℝ) * I.budget / (n : ℝ)) ≤
          (costSatisfaction I i Pstar : ℝ)

abbrev Multiwinner := @IsMultiwinnerInstance

end MixedPB


