-- Prove2me | solution 2 for Mata2024.Bridges.strictThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:33:51.766484+00:00
-- url     : https://prove2.me/submissions/24221bec-f8dd-4631-8273-d7e34766f9ba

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
  let S := {b : ℝ | 0 ≤ b ∧ g b < 1}
  let b := sInf S
  have hn : S.Nonempty := by
    obtain ⟨x,hx,hgx⟩ := ((eventually_ge_atTop (0:ℝ)).and (hL.eventually (Iio_mem_nhds hl))).exists
    exact ⟨x,hx,hgx⟩
  have hB : BddBelow S := ⟨0,fun _ hx => hx.1⟩
  have hb : 0 ≤ b := le_csInf hn (fun _ hx => hx.1)
  have hlo (a : ℝ) (ha : 0 ≤ a) (hab : a < b) : 1 ≤ g a := by
    by_contra! h
    exact hab.not_ge (csInf_le hB (show a ∈ S from ⟨ha,h⟩))
  have hhi (a : ℝ) (ha : b < a) : g a ≤ 1 := by
    obtain ⟨x,hx,hxa⟩ := exists_lt_of_csInf_lt hn ha
    exact (hM hx.1 (hb.trans ha.le) hxa.le).trans hx.2.le
  have hbel : g b ≤ 1 := by
    have H := (hr b hb).mono (show Ioi b ⊆ Ici b from fun _ h => (mem_Ioi.mp h).le)
    have E : ∀ᶠ x in 𝓝[>] b, x ∈ Ioi b := self_mem_nhdsWithin
    exact le_of_tendsto H (E.mono (fun x hx => hhi x hx))
  have hpos (h : 1 < g 0) : 0 < b := by
    by_contra! he
    have hZ := le_antisymm he hb
    exact h.not_ge (hZ ▸ hbel)
  refine ⟨hn,hb,hlo,?_,hpos,?_⟩
  · intro a ha
    rcases eq_or_lt_of_le ha with he | hl
    · exact he ▸ hbel
    · exact hhi a hl
  · intro hC hgb
    have hp := hpos hgb
    refine ⟨hp,le_antisymm hbel ?_⟩
    have H := (hC b hb).mono (show Ioo 0 b ⊆ Ici 0 from fun _ hx => hx.1.le)
    have hCl : b ∈ closure (Ioo 0 b) := by rw [closure_Ioo hp.ne]; exact ⟨hb,le_rfl⟩
    exact continuousWithinAt_const.closure_le hCl H (fun x hx => hlo x hx.1.le hx.2)
