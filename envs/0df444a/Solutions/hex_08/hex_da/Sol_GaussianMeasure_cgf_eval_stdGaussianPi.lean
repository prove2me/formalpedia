-- Prove2me | solution 1 for GaussianMeasure.cgf_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:35.24891+00:00
-- url     : https://prove2.me/submissions/7406ac8d-9eac-4388-8854-26f71b81f8e3

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_34.hex_c6.Thm_GaussianMeasure_mgf_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = t^2 / 2 := by
  unfold cgf
  rw [mgf_eval_stdGaussianPi i t]
  exact Real.log_exp (t^2 / 2)
end GaussianMeasure
