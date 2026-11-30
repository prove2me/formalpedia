-- Prove2me | solution 1 for LeastSquares.localizedBall_diam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:54.957163+00:00
-- url     : https://prove2.me/submissions/ea18d379-5cd0-4a15-b31e-ba98778f65bb

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_4f.hex_80.Thm_LeastSquares_localizedBall_diam_bound
import Theorems.hex_63.hex_58.Thm_LeastSquares_dist_empiricalMetricImage


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin n → X) :
    Metric.diam (empiricalMetricImage n x '' localizedBall H δ x) ≤ 2 * δ := by
  apply Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ 2 * δ)
  intro v₁ hv₁ v₂ hv₂
  -- v₁ = empiricalMetricImage n x g₁ for some g₁ ∈ localizedBall H δ x
  obtain ⟨g₁, hg₁, rfl⟩ := hv₁
  obtain ⟨g₂, hg₂, rfl⟩ := hv₂
  -- dist(v₁, v₂) = empiricalDist n x g₁ g₂
  rw [dist_empiricalMetricImage]
  -- Use the pointwise bound
  have h := localizedBall_diam_bound n H δ x g₁ g₂ hg₁ hg₂
  unfold empiricalDist at h
  exact h
end LeastSquares
