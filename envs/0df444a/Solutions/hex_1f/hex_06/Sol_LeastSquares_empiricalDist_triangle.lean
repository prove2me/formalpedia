-- Prove2me | solution 1 for LeastSquares.empiricalDist_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:42.732158+00:00
-- url     : https://prove2.me/submissions/52dd6976-8163-4a8b-b1c6-48e2c5ca96ff

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_a6.hex_ef.Thm_LeastSquares_empiricalNorm_add_le

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (x : Fin n → X) (g₁ g₂ g₃ : X → ℝ) :
    empiricalDist n x g₁ g₃ ≤ empiricalDist n x g₁ g₂ + empiricalDist n x g₂ g₃ := by
  unfold empiricalDist empiricalNorm
  -- Key: (g₁ - g₃) = (g₁ - g₂) + (g₂ - g₃), so use Minkowski
  have h_sum_eq : ∑ i : Fin n, (g₁ (x i) - g₃ (x i))^2 =
      ∑ i : Fin n, ((g₁ (x i) - g₂ (x i)) + (g₂ (x i) - g₃ (x i)))^2 := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  rw [h_sum_eq]
  exact empiricalNorm_add_le n (fun i => g₁ (x i) - g₂ (x i)) (fun i => g₂ (x i) - g₃ (x i))
end LeastSquares
