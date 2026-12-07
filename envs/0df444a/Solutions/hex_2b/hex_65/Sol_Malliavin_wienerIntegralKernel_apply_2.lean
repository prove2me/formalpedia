-- Prove2me | solution 2 for Malliavin.wienerIntegralKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:37:37.051484+00:00
-- url     : https://prove2.me/submissions/3623034c-9ebb-45ad-bfab-5f1f95e162a9

import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
import Definitions.hex_c9.hex_8a.Def_Malliavin_IteratedIntegral
import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
universe u_1 u_2 u_3 u_4 u_5
open Malliavin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
theorem solution (hB : IsPreBrownianReal B P) (f : IteratedKernel 1) :
    wienerIntegralKernel hB f = wienerIntegral hB (kernelToLine f) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
