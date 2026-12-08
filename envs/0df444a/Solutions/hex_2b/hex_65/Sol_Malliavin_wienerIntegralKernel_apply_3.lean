-- Prove2me | solution 3 for Malliavin.wienerIntegralKernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:27.530935+00:00
-- url     : https://prove2.me/submissions/65a93d51-2154-4df2-9101-dbca70c80500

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
  | (try unfold wienerIntegralKernel; try unfold wienerIntegral; try unfold kernelToLine; first | rfl | simp_all | ring | omega | grind | aesop)
