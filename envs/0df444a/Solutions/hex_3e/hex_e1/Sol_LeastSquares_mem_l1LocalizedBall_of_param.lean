-- Prove2me | solution 1 for LeastSquares.mem_l1LocalizedBall_of_param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:40.900911+00:00
-- url     : https://prove2.me/submissions/06513e45-a0c2-4d77-825a-f21517bb6b5e

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : l1norm θ ≤ R)
    (h_emp : empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ_star) (x i)) ≤ δ) :
    (fun y => @inner ℝ _ _ (θ - θ_star) y) ∈ l1LocalizedBall d R δ θ_star x := by
  constructor
  · -- Show membership in l1ShiftedClass
    use θ, hθ
  · -- Show empirical norm bound
    exact h_emp
end LeastSquares
