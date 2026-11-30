-- Prove2me | solution 1 for Kyprianou.Ch05.closedNullSetOpenGapV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:43.763635+00:00
-- url     : https://prove2.me/submissions/b795e16b-ac5c-48d8-a548-daeb86fae136

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- A closed null real set avoids a subinterval of every open interval. -/
theorem solution
    (C : Set ℝ) (hc : IsClosed C) (hn : volume C = 0)
    (a b : ℝ) (hab : a < b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      Disjoint (Ioo c d) C := by
  classical
  have hnon : ¬ Ioo a b ⊆ C := by
    intro h
    have hz := measure_mono_null h hn
    rw [Real.volume_Ioo] at hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hz
  obtain ⟨x, hx, hxc⟩ := Set.not_subset.mp hnon
  have hopen : IsOpen (Ioo a b \ C) := isOpen_Ioo.sdiff hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hxc⟩
  let r := min (δ / 2) (min ((x - a) / 2) ((b - x) / 2))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hr1 : r ≤ δ / 2 := min_le_left _ _
  have hr2 : r ≤ (x - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ (b - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x-r, x+r, by linarith [hx.1], by linarith, by linarith [hx.2], ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyC
  have hyb : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact (hball hyb).2 hyC

