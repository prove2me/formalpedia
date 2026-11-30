-- Prove2me | solution 1 for LeastSquares.productPMFWeight_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:28.661519+00:00
-- url     : https://prove2.me/submissions/caa7c4f1-5628-4d34-9291-63960d91e462

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hθ : l1norm θ ≤ R) (k : ℕ) :
    ∑ f : Fin k → Option (Fin d × Bool), productPMFWeight θ R hθ k f = 1 := by
  unfold productPMFWeight
  -- Use Fintype.sum_pow: (∑ a, f a) ^ n = ∑ p, ∏ i, f (p i)
  rw [← Fintype.sum_pow]
  -- For finite type, tsum = finite sum
  have hmaureySum : ∑ o, (maureyPMF θ R hθ) o = 1 := by
    have htsum := PMF.tsum_coe (maureyPMF θ R hθ)
    -- tsum on Fintype equals finite sum
    have : ∑' (a : Option (Fin d × Bool)), (maureyPMF θ R hθ) a = ∑ a, (maureyPMF θ R hθ) a := by
      apply tsum_eq_sum
      intro b hb
      exact (hb (Finset.mem_univ b)).elim
    rwa [this] at htsum
  rw [hmaureySum]
  exact one_pow k
end LeastSquares
