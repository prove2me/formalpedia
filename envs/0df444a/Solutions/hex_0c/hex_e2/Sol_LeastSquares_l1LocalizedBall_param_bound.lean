-- Prove2me | solution 1 for LeastSquares.l1LocalizedBall_param_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:36.920491+00:00
-- url     : https://prove2.me/submissions/62096962-8bc5-4ef4-b486-b44a1569df4b

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Theorems.hex_89.hex_03.Thm_LeastSquares_l1ShiftedClass_param_bound


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {h : (EuclideanSpace ℝ (Fin d)) → ℝ} (hh : h ∈ l1LocalizedBall d R δ θ_star x) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      (h = fun y => @inner ℝ _ _ Δ y) ∧
      empiricalNorm n (fun i => @inner ℝ _ _ Δ (x i)) ≤ δ := by
  obtain ⟨h_shifted, h_norm⟩ := hh
  obtain ⟨Δ, hΔ_norm, hΔ_eq⟩ := l1ShiftedClass_param_bound hθ_star h_shifted
  exact ⟨Δ, hΔ_norm, hΔ_eq, by rw [hΔ_eq] at h_norm; exact h_norm⟩
end LeastSquares
