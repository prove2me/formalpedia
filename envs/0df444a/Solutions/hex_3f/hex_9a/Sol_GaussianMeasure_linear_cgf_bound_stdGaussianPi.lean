-- Prove2me | solution 1 for GaussianMeasure.linear_cgf_bound_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:51.648295+00:00
-- url     : https://prove2.me/submissions/c9d4aad6-d52c-4b85-812e-e69669a17843

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_7b.hex_e5.Thm_P2M_GaussianMeasure_cgf_linear_sum_stdGaussianPi__caeb974f4a28

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w => ∑ i, a i * w i) (stdGaussianPi n) t ≤
      t^2 * (Real.sqrt (∑ i, (a i)^2))^2 / 2 := by
  rw [cgf_linear_sum_stdGaussianPi']
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
end GaussianMeasure
