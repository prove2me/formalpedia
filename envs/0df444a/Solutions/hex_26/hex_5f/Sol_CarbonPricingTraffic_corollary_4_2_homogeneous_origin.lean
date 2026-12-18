-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_2_homogeneous_origin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:54.379591+00:00
-- url     : https://prove2.me/submissions/a6c12851-12c8-4798-90b0-6909c30ac3c1

import Mathlib

open Filter Topology in
theorem solution {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ) (κ : ℝ)
    (hhom : ∀ s : ℝ, 0 < s → ∀ x, Ψ (s • x) = s ^ κ * Ψ x) :
    (κ ≠ 0 → Ψ 0 = 0) ∧ (κ = 0 → ContinuousAt Ψ 0 → ∀ x, Ψ x = Ψ 0) := by
  refine ⟨fun hκ => ?_, fun hκ hc x => ?_⟩
  · have h := hhom 2 (by norm_num) 0
    rw [smul_zero] at h
    have h2 : (2 : ℝ) ^ κ ≠ 1 := by
      intro h1
      have : Real.log ((2 : ℝ) ^ κ) = 0 := by rw [h1, Real.log_one]
      rw [Real.log_rpow (by norm_num)] at this
      rcases mul_eq_zero.mp this with h3 | h3
      · exact hκ h3
      · exact absurd h3 (Real.log_pos (by norm_num)).ne'
    have : (1 - (2 : ℝ) ^ κ) * Ψ 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (by linarith : (2 : ℝ) ^ κ = 1) h2
    · exact h3
  · subst hκ
    have hconst : ∀ s : ℝ, 0 < s → Ψ (s • x) = Ψ x := fun s hs => by
      rw [hhom s hs x, Real.rpow_zero, one_mul]
    have hlim : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s : ℝ => Ψ (s • x)) (𝓝[>] 0) (𝓝 (Ψ 0)) := hc.tendsto.comp hlim
    have h2 : Tendsto (fun s : ℝ => Ψ (s • x)) (𝓝[>] 0) (𝓝 (Ψ x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hconst s hs).symm
    exact tendsto_nhds_unique h2 h1
