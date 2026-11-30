-- Prove2me | solution 1 for GaussianSobolev.mollify_L2_convergence_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:43.419077+00:00
-- url     : https://prove2.me/submissions/d668f4b2-4d25-4da8-bad2-d6b57b44c79d

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_36.hex_da.Thm_GaussianSobolev_mollify_L2_convergence_gaussian_continuous

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R))
    (_hg : MemLp g 2 (stdGaussianE n)) (hg_diff : Differentiable ℝ g)
    (_hg_grad : MemLp (fun x => fderiv ℝ g x) 2 (stdGaussianE n)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hg_cont : Continuous g := hg_diff.continuous
  exact mollify_L2_convergence_gaussian_continuous hR hg_cont hg_supp
end GaussianSobolev
