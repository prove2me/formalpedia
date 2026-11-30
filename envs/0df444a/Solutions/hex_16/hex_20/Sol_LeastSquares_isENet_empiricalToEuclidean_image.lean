-- Prove2me | solution 1 for LeastSquares.isENet_empiricalToEuclidean_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:24:25.488033+00:00
-- url     : https://prove2.me/submissions/505b76d6-f0f7-4d17-b98d-49522cf0c876

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_85.hex_7c.Thm_LeastSquares_dist_euclidean_eq_sqrt_n_mul_dist_empirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    {t : Finset (EmpiricalSpace n)} {s : ℝ} {S : Set (EmpiricalSpace n)}
    (hnet : IsENet t s S) :
    IsENet (t.image (empiricalToEuclidean n))
           (s * Real.sqrt n)
           (empiricalToEuclidean n '' S) := by
  intro y hy
  rw [Set.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx_cover := hnet hx
  rw [Set.mem_iUnion₂] at hx_cover
  obtain ⟨z, hz_mem, hx_ball⟩ := hx_cover
  rw [Set.mem_iUnion₂]
  refine ⟨empiricalToEuclidean n z, Finset.mem_image.mpr ⟨z, hz_mem, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall] at hx_ball ⊢
  rw [dist_euclidean_eq_sqrt_n_mul_dist_empirical hn x z, mul_comm s (Real.sqrt n)]
  exact mul_le_mul_of_nonneg_left hx_ball (Real.sqrt_nonneg n)
end LeastSquares
