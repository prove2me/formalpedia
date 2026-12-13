-- Prove2me | solution 2 for NRR.EMP.NormalizedWeightSpace.coe_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:48.238748+00:00
-- url     : https://prove2.me/submissions/f8fc83c3-e892-4e18-96be-a6320c6c36af

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
open NRR.EMP.NormalizedWeightSpace
theorem solution :
    ((zero n : EMP.NormalizedWeightSpace n) : Fin n → ℝ) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
