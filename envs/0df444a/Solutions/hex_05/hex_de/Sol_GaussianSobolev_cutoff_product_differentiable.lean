-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:20:09.775129+00:00
-- url     : https://prove2.me/submissions/1bc2c909-71c5-45c9-80a3-5d58dd13a557

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f) : Differentiable ℝ (f * smoothCutoffR R) := by
  apply Differentiable.mul hf_diff
  exact (smoothCutoffR_contDiff hR).differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
end GaussianSobolev
