-- Prove2me | solution 1 for GaussianMeasure.integral_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:58.449175+00:00
-- url     : https://prove2.me/submissions/eb00a3ba-4967-4a59-a037-a7820c6f20e2

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_7e.hex_6e.Thm_GaussianMeasure_map_eval_stdGaussianPi
import Theorems.hex_7e.hex_89.Thm_GaussianMeasure_integral_id_gaussianReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) :
    ∫ w, w i ∂(stdGaussianPi n) = 0 := by
  have hmeas : AEMeasurable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) :=
    (measurable_pi_apply i).aemeasurable
  have hg : AEStronglyMeasurable id ((stdGaussianPi n).map (fun w => w i)) := by
    rw [map_eval_stdGaussianPi i]
    exact measurable_id.aestronglyMeasurable
  calc ∫ w, w i ∂(stdGaussianPi n)
      = ∫ x, id x ∂((stdGaussianPi n).map (fun w => w i)) := by
          rw [integral_map hmeas hg]; rfl
    _ = ∫ x, id x ∂(gaussianReal 0 1) := by rw [map_eval_stdGaussianPi i]
    _ = 0 := integral_id_gaussianReal_zero 1
end GaussianMeasure
