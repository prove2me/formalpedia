-- Prove2me | solution 1 for GaussianMeasure.mgf_mul_eval_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:26.150765+00:00
-- url     : https://prove2.me/submissions/52f6fe4f-1a60-4b91-95e4-f14afc618e7a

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
theorem _root_.solution (a : ℝ) (i : Fin n) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => a * w i) (stdGaussianPi n) t = exp ((t * a)^2 / 2) := by
  -- mgf of (a * w_i) at t equals E[exp(t * a * w_i)] = mgf of w_i at (t * a)
  unfold mgf
  have h_eq : (fun w : Fin n → ℝ => exp (t * (a * w i))) =
      (fun w => exp ((t * a) * w i)) := by ext w; ring_nf
  rw [h_eq]
  -- Now use that E[exp((t*a) * w_i)] = exp((t*a)² / 2)
  have h_mgf := mgf_eval_stdGaussianPi i (t * a)
  unfold mgf at h_mgf
  rw [h_mgf]
end GaussianMeasure
