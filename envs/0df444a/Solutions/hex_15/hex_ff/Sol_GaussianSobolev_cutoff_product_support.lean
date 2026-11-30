-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:08.115196+00:00
-- url     : https://prove2.me/submissions/61367aff-10fd-48c5-9ed8-8d085ee72e72

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_7c.hex_58.Thm_GaussianSobolev_smoothCutoffR_support_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {R : ℝ} (hR : 0 < R) :
    tsupport (f * smoothCutoffR R) ⊆ Metric.closedBall 0 (2 * R) := by
  apply subset_trans tsupport_mul_subset_right
  unfold tsupport
  rw [Metric.isClosed_closedBall.closure_subset_iff]
  exact smoothCutoffR_support_subset hR
end GaussianSobolev
