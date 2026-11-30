-- Prove2me | solution 1 for GaussianMeasure.mgf_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:09.293371+00:00
-- url     : https://prove2.me/submissions/3454b6a4-306b-43d4-bdc3-243175a43c07

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_7e.hex_6e.Thm_GaussianMeasure_map_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = exp (t^2 / 2) := by
  have h_map : (stdGaussianPi n).map (fun w => w i) = gaussianReal 0 1 := map_eval_stdGaussianPi i
  rw [mgf_gaussianReal h_map t]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
end GaussianMeasure
