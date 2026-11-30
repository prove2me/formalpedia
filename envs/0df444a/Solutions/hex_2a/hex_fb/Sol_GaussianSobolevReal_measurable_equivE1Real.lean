-- Prove2me | solution 1 for GaussianSobolevReal.measurable_equivE1Real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:36.066859+00:00
-- url     : https://prove2.me/submissions/f3f67d67-2df1-4156-8f96-a3b639a6a6cf

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_0e.hex_d2.Thm_GaussianSobolevReal_continuous_equivE1Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution : Measurable equivE1Real :=
  continuous_equivE1Real.measurable
end GaussianSobolevReal
