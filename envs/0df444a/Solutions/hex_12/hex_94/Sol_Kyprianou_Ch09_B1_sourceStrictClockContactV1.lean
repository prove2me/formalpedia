-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceStrictClockContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:47.114896+00:00
-- url     : https://prove2.me/submissions/5af237f7-43de-49f7-ab3f-be0a927c1d1a

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
set_option autoImplicit false
open Filter Set Topology
open scoped NNReal Topology

/-- The finite first strict upcrossing of a right-continuous path attains
at least the boundary, even if the crossing itself is not strict at the
first time. The exclusion of time zero from the set does not matter. -/
theorem solution (Y : ℝ≥0 → ℝ) (z : ℝ) (T : ℝ≥0)
    (hY : ContinuousWithinAt Y (Ici T) T)
    (hT : sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ z < Y s ∧ t = ↑s}
      = (T : WithTop ℝ≥0)) :
    z ≤ Y T := by
  let S : Set (WithTop ℝ≥0) := {t | ∃ s : ℝ≥0, 0 < s ∧ z < Y s ∧ t = ↑s}
  change sInf S = ↑T at hT
  have hN : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he, sInf_empty] at hT
    exact WithTop.coe_ne_top hT.symm
  by_contra! h
  have hNear : {v : ℝ≥0 | Y v < z} ∈ 𝓝[≥] T := hY.tendsto (Iio_mem_nhds h)
  obtain ⟨b, hb, hnb⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset
    (lt_add_of_pos_right T (zero_lt_one : 0 < (1 : ℝ≥0)))).1 hNear
  have hlt : sInf S < (↑b : WithTop ℝ≥0) := by rw [hT]; exact WithTop.coe_lt_coe.mpr hb.1
  obtain ⟨v, hv, hvb⟩ := exists_lt_of_csInf_lt hN hlt
  have hTv : (↑T : WithTop ℝ≥0) ≤ v := by
    rw [← hT]
    exact csInf_le ⟨⊥, fun _ _ => bot_le⟩ hv
  obtain ⟨u, hu, hz, rfl⟩ := hv
  exact hz.not_ge (le_of_lt (hnb ⟨WithTop.coe_le_coe.mp hTv, WithTop.coe_lt_coe.mp hvb⟩))
