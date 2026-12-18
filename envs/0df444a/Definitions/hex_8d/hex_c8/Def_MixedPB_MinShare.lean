-- Prove2me | Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
-- name    : MixedPB_MinShare
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:04.366651+00:00
-- url     : https://prove2.me/theorems/8dc842f1-6eeb-5ab4-88ec-af07e70e1b19
-- title:
--   Minimum voter budget share
-- statement:
--   Definition 9, normalized by the instance budget rather than the MES budget.
-- source:
--   arXiv:2606.23320v2, Definition 9, PDF p. 9

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 9, normalized by the instance budget `B`. -/
def IsMinimumVoterBudgetShare (I : Instance n P) (π b : Fin n → ℝ) (αM : ℝ) : Prop :=
  ∃ L, IsMinimumEndowment π b L ∧ αM = L * (n : ℝ) / I.budget

abbrev MinShare := @IsMinimumVoterBudgetShare

end MixedPB


