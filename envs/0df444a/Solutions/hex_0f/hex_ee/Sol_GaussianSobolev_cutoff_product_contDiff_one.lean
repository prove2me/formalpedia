-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_contDiff_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:47.778811+00:00
-- url     : https://prove2.me/submissions/b43e906a-5c18-4db7-aaea-0d0eba5c6cd3

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_05.hex_de.Thm_GaussianSobolev_cutoff_product_differentiable
import Theorems.hex_7e.hex_1d.Thm_GaussianSobolev_cutoff_product_fderiv_continuous

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ContDiff ℝ 1 (f * smoothCutoffR R) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨cutoff_product_differentiable hR hf_diff,
         cutoff_product_fderiv_continuous hR hf_diff hf_grad_cont⟩
end GaussianSobolev
