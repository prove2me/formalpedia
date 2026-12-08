-- Prove2me | solution 2 for GaussianSobolevReal.measurable_equivE1Real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.446468+00:00
-- url     : https://prove2.me/submissions/f0949ba4-8f33-4caf-8365-5a8ba81f38e9

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
theorem solution : Measurable equivE1Real := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold equivE1Real; first | fun_prop | continuity | measurability | simp_all | aesop)
