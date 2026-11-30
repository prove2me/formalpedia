-- Prove2me | solution 1 for LeastSquares.mem_l1LocalizedBall_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:31.028968+00:00
-- url     : https://prove2.me/submissions/7c96b962-c63e-4297-bb88-09d39c47e33f

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {h : (EuclideanSpace ℝ (Fin d)) → ℝ} :
    h ∈ l1LocalizedBall d R δ θ_star x ↔
    h ∈ l1ShiftedClass d R θ_star ∧ empiricalNorm n (fun i => h (x i)) ≤ δ := Iff.rfl
end LeastSquares
