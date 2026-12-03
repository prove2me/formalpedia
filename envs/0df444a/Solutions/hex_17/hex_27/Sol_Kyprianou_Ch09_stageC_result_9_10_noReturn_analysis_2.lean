-- Prove2me | solution 2 for Kyprianou.Ch09.stageC_result_9_10_noReturn_analysis
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T00:44:08.458773+00:00
-- url     : https://prove2.me/submissions/2a0a9fc3-3a7a-4b1c-9033-e040a6353c3c

import Mathlib
set_option autoImplicit false
open Filter Topology

theorem solution :
  ∀ (f g : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt f (g t) t) →
    (∀ t : ℝ, 0 ≤ t → 0 < f t → 0 < g t) →
    ∀ x : ℝ, 0 ≤ x → 0 < f x →
      ∀ y : ℝ, x ≤ y → f x ≤ f y := by
  intro f g hderiv hpos x hx hfx y hxy
  by_contra hlt
  push Not at hlt
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  let A : Set ℝ := {t ∈ Set.Icc x y | ∀ u ∈ Set.Icc x t, f x ≤ f u}
  have hxA : x ∈ A := ⟨⟨le_rfl, hxy⟩, fun u hu => by
    have : u = x := le_antisymm hu.2 hu.1
    rw [this]⟩
  have hbdd : BddAbove A := ⟨y, fun t ht => ht.1.2⟩
  let t₀ := sSup A
  have hxt₀ : x ≤ t₀ := le_csSup hbdd hxA
  have ht₀y : t₀ ≤ y := csSup_le ⟨x, hxA⟩ fun t ht => ht.1.2
  -- Show f x ≤ f u for all u ∈ [x, t₀]
  have hle_t₀ : ∀ u ∈ Set.Icc x t₀, f x ≤ f u := by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with hult | rfl
    · rcases exists_lt_of_lt_csSup ⟨x, hxA⟩ hult with ⟨t, htA, hut⟩
      exact htA.2 u ⟨hu.1, le_of_lt hut⟩
    · -- Continuity at t₀ from the left (or t₀ = x)
      rcases eq_or_lt_of_le hxt₀ with hEq | hxlt
      · rw [← hEq]
      · by_contra hbad
        push Not at hbad
        have hopen : IsOpen {u : ℝ | f u < f x} := isOpen_lt hcont continuous_const
        have hmem : t₀ ∈ {u : ℝ | f u < f x} := hbad
        rcases Metric.isOpen_iff.mp hopen t₀ hmem with ⟨ε, hε, hball⟩
        let u := max x (t₀ - ε / 2)
        have hult : u < t₀ := by
          dsimp [u]
          exact max_lt hxlt (by linarith)
        have hu_ge : x ≤ u := le_max_left _ _
        have hu_dist : dist u t₀ < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hult)]
          have : t₀ - ε / 2 ≤ u := le_max_right _ _
          linarith
        have hfu_lt : f u < f x := hball hu_dist
        rcases exists_lt_of_lt_csSup ⟨x, hxA⟩ hult with ⟨t, htA, hut⟩
        have hfu_ge : f x ≤ f u := htA.2 u ⟨hu_ge, le_of_lt hut⟩
        linarith
  have hft₀_ge : f x ≤ f t₀ := hle_t₀ t₀ ⟨hxt₀, le_rfl⟩
  have hft₀_pos : 0 < f t₀ := lt_of_lt_of_le hfx hft₀_ge
  have ht₀_lt_y : t₀ < y := by
    rcases lt_or_eq_of_le ht₀y with h | h
    · exact h
    · rw [h] at hft₀_ge; linarith
  have hgt₀_pos : 0 < g t₀ := hpos t₀ (le_trans hx hxt₀) hft₀_pos
  -- Since deriv f t₀ = g t₀ > 0, f strictly increases on (t₀, t₀ + δ)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hderiv t₀))
  have hev : ∀ᶠ u in 𝓝[≠] t₀, 0 < slope f t₀ u :=
    hslope.eventually (Ioi_mem_nhds hgt₀_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδ_prop⟩
  let t₁ := min y (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_y (by linarith)
  have ht₁A : t₁ ∈ A := by
    refine ⟨⟨le_trans hxt₀ (le_of_lt ht₀_lt_t₁), min_le_left _ _⟩, fun u hu => ?_⟩
    by_cases hut₀ : u ≤ t₀
    · exact hle_t₀ u ⟨hu.1, hut₀⟩
    · push Not at hut₀
      have hdist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hut₀)]
        have : u ≤ t₀ + δ / 2 := le_trans hu.2 (min_le_right _ _)
        linarith
      have hsl : 0 < slope f t₀ u := hδ_prop hdist (ne_of_gt hut₀)
      rw [slope_def_field] at hsl
      have hsub_pos : 0 < u - t₀ := sub_pos.mpr hut₀
      have hdiff : 0 < f u - f t₀ := (div_pos_iff_of_pos_right hsub_pos).mp hsl
      linarith
  have ht₁_le_t₀ : t₁ ≤ t₀ := le_csSup hbdd ht₁A
  linarith
