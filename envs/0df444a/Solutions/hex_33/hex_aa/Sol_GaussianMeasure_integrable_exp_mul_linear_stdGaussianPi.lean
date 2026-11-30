-- Prove2me | solution 1 for GaussianMeasure.integrable_exp_mul_linear_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:28.77911+00:00
-- url     : https://prove2.me/submissions/6d5bdf2b-aa7d-40aa-8856-a9df66479afe

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_2f.hex_6f.Thm_GaussianMeasure_measurable_mul_eval
import Theorems.hex_a3.hex_07.Thm_GaussianMeasure_iIndepFun_mul_eval_stdGaussianPi
import Theorems.hex_a5.hex_b9.Thm_GaussianMeasure_integrable_exp_mul_mul_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (t : ℝ) :
    Integrable (fun w => exp (t * ∑ i, a i * w i)) (stdGaussianPi n) := by
  -- Use the independence-based integrability theorem
  have h := (iIndepFun_mul_eval_stdGaussianPi a).integrable_exp_mul_sum
    (fun i => measurable_mul_eval a i)
    (s := Finset.univ)
    (fun i _ => integrable_exp_mul_mul_eval_stdGaussianPi (a i) i t)
  -- The goal and h differ only by how the sum is written
  refine h.congr ?_
  filter_upwards with w
  simp only [Finset.sum_apply]
end GaussianMeasure
