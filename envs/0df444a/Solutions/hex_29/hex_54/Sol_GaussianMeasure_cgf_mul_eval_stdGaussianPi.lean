-- Prove2me | solution 1 for GaussianMeasure.cgf_mul_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:02.072841+00:00
-- url     : https://prove2.me/submissions/bdd89259-f7e3-4429-8191-dc4f51a22414

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_2c.hex_3a.Thm_GaussianMeasure_mgf_mul_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : ℝ) (i : Fin n) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => a * w i) (stdGaussianPi n) t = (t * a)^2 / 2 := by
  unfold cgf
  rw [mgf_mul_eval_stdGaussianPi a i t]
  exact Real.log_exp ((t * a)^2 / 2)
end GaussianMeasure
