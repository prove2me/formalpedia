-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictUpperCrossingDetectedOnDenseTimesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:45:55.639564+00:00
-- url     : https://prove2.me/submissions/ac6f48c3-dc3c-4f10-acdf-7903d141c699

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

private theorem strictBeforeDense (f : ℝ≥0 → ℝ)
    (hf : ∀ u, ContinuousWithinAt f (Ici u) u)
    (S : Set ℝ≥0) (hS : Dense S) (a : ℝ) (t : ℝ≥0) :
    (∃ u : ℝ≥0, 0 < u ∧ u < t ∧ a < f u) ↔
      ∃ u : S, 0 < u.1 ∧ u.1 < t ∧ a < f u.1 := by
  constructor
  · rintro ⟨u, hp, hut, hcross⟩
    have hr : {s | a < f s} ∈ 𝓝[>] u :=
      ((hf u).mono Ioi_subset_Ici_self).tendsto (Ioi_mem_nhds hcross)
    obtain ⟨b, hb', hb⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hut).1 hr
    have hub : u < b := hb'.1
    have hbt : b ≤ t := hb'.2
    obtain ⟨w, hwS, hwI⟩ := hS.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hub)
    exact ⟨⟨w, hwS⟩, hp.trans hwI.1, hwI.2.trans_le hbt, hb hwI⟩
  · rintro ⟨u, hu, ht, hcross⟩
    exact ⟨u.1, hu, ht, hcross⟩

theorem solution (f : ℝ≥0 → ℝ) (hf : ∀ u, ContinuousWithinAt f (Ici u) u)
    (S : Set ℝ≥0) (hS : Dense S) (a : ℝ) :
    (∀ t : ℝ≥0,
      (∃ u : ℝ≥0, 0 < u ∧ u ≤ t ∧ a < f u) ↔
        (0 < t ∧ a < f t) ∨ (∃ u : S, 0 < u.1 ∧ u.1 < t ∧ a < f u.1)) ∧
    (tauPlus (fun u (_ : Unit) => f u) a () ≠ ⊤ ↔
      ∃ u : {u : S // 0 < u.1}, a < f u.1.1) := by
  constructor
  · intro t
    constructor
    · rintro ⟨u, hpu, hut, hc⟩
      rcases eq_or_lt_of_le hut with rfl | hlt
      · exact Or.inl ⟨hpu, hc⟩
      · exact Or.inr ((strictBeforeDense f hf S hS a t).1 ⟨u,hpu,hlt,hc⟩)
    · rintro (⟨ht, hc⟩ | ⟨u, hpu, hut, hc⟩)
      · exact ⟨t, ht, le_rfl, hc⟩
      · exact ⟨u.1, hpu, hut.le, hc⟩
  · unfold tauPlus
    rw [← lt_top_iff_ne_top, sInf_lt_iff]
    constructor
    · rintro ⟨_, ⟨u, hp, rfl, hc⟩, _⟩
      obtain ⟨t, hut⟩ := exists_gt u
      obtain ⟨w, hwp, _, hwc⟩ := (strictBeforeDense f hf S hS a t).1 ⟨u,hp,hut,hc⟩
      exact ⟨⟨w, hwp⟩, hwc⟩
    · rintro ⟨u, hc⟩
      exact ⟨(u.1.1 : WithTop ℝ≥0), ⟨u.1.1, u.2, rfl, hc⟩, WithTop.coe_lt_top _⟩
