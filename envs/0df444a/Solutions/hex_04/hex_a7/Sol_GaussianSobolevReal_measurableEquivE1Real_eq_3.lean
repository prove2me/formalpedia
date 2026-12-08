-- Prove2me | solution 3 for GaussianSobolevReal.measurableEquivE1Real_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:52.005072+00:00
-- url     : https://prove2.me/submissions/46e02f60-ac36-49f4-a9b3-1c96a621b415

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
theorem solution : ⇑measurableEquivE1Real = equivE1Real := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold measurableEquivE1Real; try unfold equivE1Real; first | fun_prop | continuity | measurability | simp_all | aesop)
