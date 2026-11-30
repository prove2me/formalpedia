-- Prove2me | solution 1 for LeastSquares.l1LocalizedBall_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:50.750676+00:00
-- url     : https://prove2.me/submissions/cbf3cc08-9e4d-49d4-9914-5774397518de

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ₁ δ₂ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hδ : δ₁ ≤ δ₂) :
    l1LocalizedBall d R δ₁ θ_star x ⊆ l1LocalizedBall d R δ₂ θ_star x := by
  intro h ⟨h_mem, h_norm⟩
  exact ⟨h_mem, le_trans h_norm hδ⟩
end LeastSquares
