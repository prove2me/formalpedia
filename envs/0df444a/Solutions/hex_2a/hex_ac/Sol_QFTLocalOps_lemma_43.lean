-- Prove2me | solution 1 for QFTLocalOps.lemma_43
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T08:17:36.294488+00:00
-- url     : https://prove2.me/submissions/a2555c38-fcff-4f3e-aa9e-41e9e354bc6d

import Mathlib
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl

open Filter

/-! Solution to `QFTLocalOps.lemma_43` (Mandrysch, Simmons, Navascués, arXiv:2607.12976v2,
Lemma 43, corrected to sequences). Each orbit `k ↦ c k v` converges, hence is bounded; the
uniform boundedness principle (`banach_steinhaus`) then bounds `‖c k‖`. No reused code. -/

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℕ → H →L[ℂ] H) (c₀ : H →L[ℂ] H) (hc : QFTLocalOps.StrongTendsto c atTop c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖c k‖ ≤ C := by
  have hpt : ∀ v : H, ∃ C, ∀ k, ‖c k v‖ ≤ C := by
    intro v
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).1
      (Metric.isBounded_range_of_tendsto _ (hc v))
    refine ⟨r, fun k => ?_⟩
    have hk := hr (Set.mem_range_self k)
    rwa [Metric.mem_closedBall, dist_zero_right] at hk
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  exact ⟨max C' 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun k => (hC' k).trans (le_max_left _ _)⟩
