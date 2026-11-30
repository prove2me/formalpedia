-- Prove2me | solution 1 for GaussianSobolevReal.smoothCutoffRReal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:59.150531+00:00
-- url     : https://prove2.me/submissions/fc542954-9a0b-4acc-8d9f-64486475933e

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_1a.hex_88.Thm_GaussianSobolev_smoothCutoff_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (R : ℝ) (x : ℝ) : 0 ≤ smoothCutoffRReal R x :=
  GaussianSobolev.smoothCutoff_nonneg _
end GaussianSobolevReal
