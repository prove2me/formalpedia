-- Prove2me | solution 2 for Sendov.sumEraseProd_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:00.823651+00:00
-- url     : https://prove2.me/submissions/215698f4-2125-45e8-98db-5909de43eccf

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
set_option autoImplicit false
open Sendov
open Polynomial Multiset
variable {n : ℕ} {a c : ℂ} {z q : Multiset ℂ} {p : ℂ[X]}
theorem solution : sumEraseProd 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
