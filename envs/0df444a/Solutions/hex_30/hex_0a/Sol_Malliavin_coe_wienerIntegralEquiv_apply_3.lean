-- Prove2me | solution 3 for Malliavin.coe_wienerIntegralEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:32.153592+00:00
-- url     : https://prove2.me/submissions/5b3c5bd8-b539-47f3-b799-0ebf0070fe24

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
  | (try unfold RandomL2; try unfold wienerIntegral; first | rfl | simp_all | ring | omega | grind | aesop)
