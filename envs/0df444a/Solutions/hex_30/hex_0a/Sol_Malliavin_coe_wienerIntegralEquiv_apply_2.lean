-- Prove2me | solution 2 for Malliavin.coe_wienerIntegralEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:38:55.776742+00:00
-- url     : https://prove2.me/submissions/575d454d-e46b-47bc-a830-c63c648b6ddc

import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
import Definitions.hex_c8.hex_96.Def_Malliavin_FubiniLift
import Definitions.hex_5f.hex_10.Def_Malliavin_MalliavinDerivative
import Mathlib.Tactic.Recall
import Definitions.hex_2f.hex_23.Def_Malliavin_TimeDerivative
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
theorem solution (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 nonnegativeLebesgueMeasure) :
    (wienerIntegralEquiv hB f : RandomL2 P) = wienerIntegral hB f := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
