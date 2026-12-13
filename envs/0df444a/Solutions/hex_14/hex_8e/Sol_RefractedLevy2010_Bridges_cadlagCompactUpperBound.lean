-- Prove2me | solution 1 for RefractedLevy2010.Bridges.cadlagCompactUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:26.570524+00:00
-- url     : https://prove2.me/submissions/417e4dca-93b5-4cf7-8ee3-eda3ffd7c8b2

import Mathlib

open Set Filter
open scoped NNReal Topology

theorem solution (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ s : ℝ≥0, s ≤ T → f s ≤ M := by
  classical
  have h (t : ℝ≥0) : ∃ C : ℝ, {s | f s ≤ C} ∈ 𝓝 t := by
    obtain ⟨l,hLt⟩ : ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l) := by
      by_cases ht : 0 < t
      · exact hL t ht
      · have hz : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
        have he : Iio t = ∅ := by subst t; exact Iio_bot
        rw [he,nhdsWithin_empty]
        exact ⟨0,tendsto_bot⟩
    let C := max (l+1) (f t+1)
    have hAl : ∀ᶠ s in 𝓝[<] t, f s < l+1 :=
      hLt (Iio_mem_nhds (lt_add_of_pos_right l zero_lt_one))
    have hBl : ∀ᶠ s in 𝓝[≥] t, f s < f t+1 :=
      (hR t).tendsto (Iio_mem_nhds (lt_add_of_pos_right (f t) zero_lt_one))
    have hA : ∀ᶠ s in 𝓝[<] t, f s ≤ C := hAl.mono fun _ H => H.le.trans (le_max_left _ _)
    have hB : ∀ᶠ s in 𝓝[≥] t, f s ≤ C := hBl.mono fun _ H => H.le.trans (le_max_right _ _)
    have hu : Iio t ∪ Ici t = univ := Iio_union_Ici
    refine ⟨C,?_⟩
    rw [← nhdsWithin_univ t,← hu,nhdsWithin_union,← Filter.Eventually]
    exact eventually_sup.mpr ⟨hA,hB⟩
  choose C hN using h
  obtain ⟨J,hJ,hcover⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).elim_nhds_subcover
    (fun t => {s | f s ≤ C t}) (fun t _ => hN t)
  have hFin : BddAbove (C '' (J : Set ℝ≥0)) := (J.finite_toSet.image C).bddAbove
  obtain ⟨M,hM⟩ := hFin
  refine ⟨M,fun s hs => ?_⟩
  obtain ⟨t,ht,ht'⟩ := mem_iUnion₂.mp (hcover (show s ∈ Icc 0 T from ⟨bot_le,hs⟩))
  exact (show f s ≤ C t from ht').trans (hM ⟨t,ht,rfl⟩)
