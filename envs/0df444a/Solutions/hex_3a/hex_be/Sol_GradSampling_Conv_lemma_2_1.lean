-- Prove2me | solution 1 for GradSampling.Conv.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:55:53.458833+00:00
-- url     : https://prove2.me/submissions/f9d611d2-ea0d-4dc5-bef1-e7da42935fd3

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

theorem solution {n : ℕ} (G : Set (EuclideanSpace ℝ (Fin n))) (hGc : IsCompact G) (hGcv : Convex ℝ G)
    (hGne : G.Nonempty) :
    IsLeast {s : ℝ | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 ∧ IsGreatest ((fun g => inner ℝ g d) '' G) s}
        (-Metric.infDist 0 G) ∧
      ∀ gbar ∈ G, ‖gbar‖ = Metric.infDist 0 G →
        ‖-(‖gbar‖⁻¹ • gbar)‖ ≤ 1 ∧
          IsGreatest ((fun g => inner ℝ g (-(‖gbar‖⁻¹ • gbar))) '' G) (-Metric.infDist 0 G) := by
  have key : ∀ gbar ∈ G, ‖gbar‖ = Metric.infDist 0 G →
      ‖-(‖gbar‖⁻¹ • gbar)‖ ≤ 1 ∧
        IsGreatest ((fun g => inner ℝ g (-(‖gbar‖⁻¹ • gbar))) '' G) (-Metric.infDist 0 G) := by
    intro gbar hg hn
    have hproj : ∀ w ∈ G, ‖gbar‖ ^ 2 ≤ inner ℝ gbar w := by
      have hinf : ‖(0 : EuclideanSpace ℝ (Fin n)) - gbar‖ = ⨅ w : G, ‖(0 : EuclideanSpace ℝ (Fin n)) - w‖ := by
        rw [zero_sub, norm_neg, hn, Metric.infDist_eq_iInf]
        simp [dist_eq_norm]
      have := (norm_eq_iInf_iff_real_inner_le_zero hGcv hg).1 hinf
      intro w hw
      have h1 := this w hw
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_neg, norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne ‖gbar‖ 0 with h | h
      · simp [h]
      · rw [inv_mul_cancel₀ h]
    · refine ⟨gbar, hg, ?_⟩
      simp only
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hn]
      rcases eq_or_ne ‖gbar‖ 0 with h | h
      · simp [h]
      · field_simp
    · rintro _ ⟨w, hw, rfl⟩
      simp only
      rw [inner_neg_right, real_inner_smul_right, ← hn]
      have := hproj w hw
      rcases eq_or_ne ‖gbar‖ 0 with h | h
      · simp [h]
      · have hpos : 0 < ‖gbar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
        rw [neg_le_neg_iff, le_inv_mul_iff₀ hpos]
        rw [real_inner_comm]; nlinarith
  refine ⟨?_, key⟩
  obtain ⟨gbar, hg, hd⟩ := hGc.exists_infDist_eq_dist hGne 0
  have hn : ‖gbar‖ = Metric.infDist 0 G := by rw [hd, dist_zero_left]
  refine ⟨⟨_, (key gbar hg hn).1, (key gbar hg hn).2⟩, ?_⟩
  rintro s ⟨d, hd1, hmem, hub⟩
  have h1 := hub ⟨gbar, hg, rfl⟩
  simp only at h1
  have h2 : -(‖gbar‖ * ‖d‖) ≤ inner ℝ gbar d := by
    have := abs_real_inner_le_norm gbar d
    linarith [neg_abs_le (inner ℝ gbar d)]
  have h3 : ‖gbar‖ * ‖d‖ ≤ ‖gbar‖ := mul_le_of_le_one_right (norm_nonneg _) hd1
  rw [← hn]; linarith
