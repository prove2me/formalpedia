-- Prove2me | solution 1 for Mata2024.Bridges.strictThreshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:32:10.130965+00:00
-- url     : https://prove2.me/submissions/afdacc31-b02c-4f81-92cd-79f7f2d0a286

import Mathlib
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (g : ℝ → ℝ)
    (hM : AntitoneOn g (Ici 0)) (hr : ∀ b ≥ 0, ContinuousWithinAt g (Ici b) b)
    (l : ℝ) (hl : l < 1) (hL : Tendsto g atTop (𝓝 l)) :
    let S := {b : ℝ | 0 ≤ b ∧ g b < 1}
    let b := sInf S
    S.Nonempty ∧ 0 ≤ b ∧
    (∀ a ≥ 0, a < b → 1 ≤ g a) ∧ (∀ a ≥ b, g a ≤ 1) ∧
    (1 < g 0 → 0 < b) ∧
    (ContinuousOn g (Ici 0) → 1 < g 0 → 0 < b ∧ g b = 1) := by
  intro S b
  have hne : S.Nonempty := by
    have h1 : ∀ᶠ x in atTop, g x < 1 := hL.eventually (gt_mem_nhds hl)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    exact ⟨max N 0, le_max_right _ _, hN _ (le_max_left _ _)⟩
  have hb0 : 0 ≤ b := le_csInf hne (fun x hx => hx.1)
  have h3 : ∀ a ≥ 0, a < b → 1 ≤ g a := by
    intro a ha hab
    by_contra h
    push_neg at h
    have : b ≤ a := csInf_le ⟨0, fun x hx => hx.1⟩ ⟨ha, h⟩
    linarith
  have h4' : ∀ a > b, g a < 1 := by
    intro a hab
    obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt hne hab
    exact lt_of_le_of_lt (hM (mem_Ici.2 hs.1) (mem_Ici.2 (hs.1.trans hsa.le)) hsa.le) hs.2
  have h4 : ∀ a ≥ b, g a ≤ 1 := by
    intro a ha
    rcases ha.lt_or_eq with h | h
    · exact (h4' a h).le
    · subst h
      have hc := hr b hb0
      have hlim : Tendsto g (𝓝[Ioi b] b) (𝓝 (g b)) :=
        hc.mono_left (nhdsWithin_mono _ (fun x hx => mem_Ici.2 (le_of_lt hx)))
      haveI : (𝓝[Ioi b] b).NeBot := inferInstance
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (h4' x hx).le
  refine ⟨hne, hb0, h3, h4, fun h => ?_, fun hcont h => ?_⟩
  · rcases hb0.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have := h4 0 (by rw [← h'])
      linarith
  · have hpos : 0 < b := by
      rcases hb0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have := h4 0 (by rw [← h'])
        linarith
    refine ⟨hpos, le_antisymm (h4 b le_rfl) ?_⟩
    have hc : ContinuousWithinAt g (Ico 0 b) b :=
      ((hcont b (mem_Ici.2 hb0)).mono (fun x hx => mem_Ici.2 hx.1))
    haveI : (𝓝[Ico 0 b] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      rw [closure_Ico hpos.ne]
      exact right_mem_Icc.2 hpos.le
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using h3 x hx.1 hx.2
