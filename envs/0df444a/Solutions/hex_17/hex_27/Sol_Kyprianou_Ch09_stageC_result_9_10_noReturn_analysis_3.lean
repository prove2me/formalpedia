-- Prove2me | solution 3 for Kyprianou.Ch09.stageC_result_9_10_noReturn_analysis
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T01:06:43.167384+00:00
-- url     : https://prove2.me/submissions/39642008-0940-4226-8366-8816633150a9

import Mathlib
set_option autoImplicit false
open Filter Topology

theorem solution :
    ∀ (f g : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt f (g t) t) →
      (∀ t : ℝ, 0 ≤ t → 0 < f t → 0 < g t) →
      ∀ x : ℝ, 0 ≤ x → 0 < f x →
        ∀ y : ℝ, x ≤ y → f x ≤ f y := by
  intro f g hderiv hpos x hx hxpos y hxy
  by_contra hcon
  push_neg at hcon
  -- A = initial segment of [x, y] on which f stays ≥ f x; t0 = sup A.
  set A : Set ℝ := {t | x ≤ t ∧ t ≤ y ∧ ∀ u, x ≤ u → u ≤ t → f x ≤ f u} with hAdef
  have hxA : x ∈ A := by
    refine ⟨le_refl x, hxy, fun u hu1 hu2 => ?_⟩
    have hux : u = x := le_antisymm hu2 hu1
    rw [hux]
  have hBdd : BddAbove A := ⟨y, fun t ht => ht.2.1⟩
  have hNe : A.Nonempty := ⟨x, hxA⟩
  set t0 := sSup A with ht0def
  have ht0x : x ≤ t0 := le_csSup hBdd hxA
  have ht0y : t0 ≤ y := csSup_le hNe (fun t ht => ht.2.1)
  have hbarrier : ∀ u, x ≤ u → u < t0 → f x ≤ f u := by
    intro u hxu hu
    obtain ⟨t, htA, hut⟩ := exists_lt_of_lt_csSup hNe hu
    exact htA.2.2 u hxu (le_of_lt hut)
  have hf_t0 : f x ≤ f t0 := by
    by_cases hxt : t0 = x
    · exact le_of_eq (congrArg f hxt).symm
    · rcases lt_or_ge (f t0) (f x) with hlt | hge
      swap
      · exact hge
      have hc := (hderiv t0).continuousAt
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ, hδ, hδε⟩ := hc (f x - f t0) (sub_pos.mpr hlt)
      set u := max x (t0 - δ / 2) with hu
      have hxt' : x < t0 := lt_of_le_of_ne ht0x (fun h => hxt h.symm)
      have hu_lt : u < t0 := max_lt hxt' (by linarith)
      have hxu : x ≤ u := le_max_left _ _
      have hdist : dist u t0 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hu_lt))]
        have h1 : t0 - δ / 2 ≤ u := le_max_right _ _
        linarith
      have hfu := hδε hdist
      rw [Real.dist_eq] at hfu
      have hfu2 : f u < f x := by
        have h2 := (abs_lt.mp hfu).2
        linarith
      by_cases hux : u = x
      · rw [hux] at hfu2; exact absurd hfu2 (lt_irrefl _)
      · exact absurd hfu2 (not_lt.mpr (hbarrier u hxu hu_lt))
  have hft0pos : 0 < f t0 := lt_of_lt_of_le hxpos hf_t0
  have ht0_lt_y : t0 < y := by
    refine lt_of_le_of_ne ht0y (fun h => ?_)
    rw [h] at hf_t0
    exact not_le.mpr hcon hf_t0
  have hg : 0 < g t0 := hpos t0 (le_trans hx ht0x) hft0pos
  -- Slope at t0 is eventually > g t0 / 2 > 0 in the punctured neighbourhood.
  have hslope := hderiv t0
  rw [hasDerivAt_iff_tendsto_slope] at hslope
  have hev : ∀ᶠ u in 𝓝[≠] t0, g t0 / 2 < slope f t0 u :=
    hslope (Ioi_mem_nhds (half_lt_self hg))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hslopepos : ∀ u, dist u t0 < δ → t0 < u → f t0 < f u := by
    intro u hdist hu
    have hs := hδ hdist (ne_of_gt hu)
    have hpos' : 0 < slope f t0 u := lt_trans (half_pos hg) hs
    rw [slope, vsub_eq_sub, smul_eq_mul] at hpos'
    have hupos : (0 : ℝ) < u - t0 := sub_pos.mpr hu
    have hprod : 0 < (u - t0)⁻¹ * (f u - f t0) := hpos'
    have := (mul_pos_iff_of_pos_left (inv_pos.mpr hupos)).mp hprod
    linarith
  -- Extend A past t0, contradiction.
  set t1 := min y (t0 + δ / 2) with ht1def
  have ht1_gt : t0 < t1 := lt_min ht0_lt_y (by linarith)
  have ht1A : t1 ∈ A := by
    refine ⟨le_trans ht0x (le_of_lt ht1_gt), min_le_left _ _, fun w hw1 hw2 => ?_⟩
    have hw_t1 : w ≤ t0 + δ / 2 := le_trans hw2 (min_le_right _ _)
    rcases lt_trichotomy w t0 with hwt | hwt | hwt
    · exact hbarrier w hw1 hwt
    · rw [hwt]; exact hf_t0
    · have hdist : dist w t0 < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hwt)]
        linarith
      have := hslopepos w hdist hwt
      linarith
  have := le_csSup hBdd ht1A
  linarith
