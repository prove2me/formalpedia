-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedEntranceClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:22.068482+00:00
-- url     : https://prove2.me/submissions/6ad0f083-35b7-450b-91e7-c466bf3de9ac

import Mathlib
open Set
open scoped NNReal ENNReal
noncomputable section

theorem solution (f : ℝ≥0 → ℝ) (A : Set ℝ) (τ : ℝ≥0)
    (hBefore : ∀ t < τ, f t ∉ A) :
    (⨅ t : ℝ≥0, ⨅ (_ : f t ∈ A), (t : ℝ≥0∞)) =
      (τ : ℝ≥0∞) + ⨅ s : ℝ≥0, ⨅ (_ : f (τ+s) ∈ A), (s : ℝ≥0∞) := by
  rw [ENNReal.add_iInf₂]
  apply le_antisymm
  · apply le_iInf₂
    intro s hs
    rw [← ENNReal.coe_add]
    exact (iInf_le _ (τ+s)).trans (iInf_le _ hs)
  · apply le_iInf₂
    intro t ht
    have hτt : τ ≤ t := le_of_not_gt fun h => hBefore t h ht
    have hEq : τ+(t-τ) = t := by rw [add_comm,tsub_add_cancel_of_le hτt]
    have hHit : f (τ+(t-τ)) ∈ A := by rwa [hEq]
    refine ((iInf_le _ (t-τ)).trans (iInf_le _ hHit)).trans ?_
    rw [← ENNReal.coe_add,hEq]
