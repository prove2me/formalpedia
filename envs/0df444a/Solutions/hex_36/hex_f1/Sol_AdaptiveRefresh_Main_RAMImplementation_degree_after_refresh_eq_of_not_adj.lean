-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.degree_after_refresh_eq_of_not_adj
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:20:09.428685+00:00
-- url     : https://prove2.me/submissions/8ce4cfc0-e6c8-4cc3-893f-c0dd69b7fb78

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

lemma list_ext_perm_length {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup h1 h2).mpr heq).length_eq

theorem _root_.solution {b : SampledBases} {G : Graph}
    {H H' H_rem selectedEdges : List ℕ} {halves halves' : ℕ → List ℕ}
    {w w' : ℕ → ℝ} {nm nm' : ℕ → ℕ} {rm rm' : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm)
    (hinv' : SampledGraphInv b G H' halves' w' nm' rm')
    (u v : Fin b.n) (huv : v ≠ u)
    (hperm : H'.Perm (H_rem ++ selectedEdges))
    (hrem_perm : H_rem.Perm (H.filter (fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)))
    (hsel_inc : ∀ idx ∈ selectedEdges, idx < G.length ∧
      let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val)
    (hnot_old : ∀ x ∈ halves u.val,
      let idx := nm (b.halfEdgeIdxBase + x)
      (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val)
    (hnot_new : ∀ x ∈ halves' u.val,
      let idx := nm' (b.halfEdgeIdxBase + x)
      (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) :
    (halves' v.val).length = (halves v.val).length := by
  apply list_ext_perm_length (hinv'.half_inv v.val v.isLt).nodup (hinv.half_inv v.val v.isLt).nodup
  intro h
  rw [hinv'.half_spec v.val v.isLt h, hinv.half_spec v.val v.isLt h]
  constructor
  · rintro ⟨idx, hmem', hlt, hp⟩
    have hm := hperm.mem_iff.mp hmem'
    rcases List.mem_append.mp hm with hr | hs
    · have hf := (List.mem_filter.mp (hrem_perm.mem_iff.mp hr)).1
      exact ⟨idx, hf, hlt, hp⟩
    · exfalso
      obtain ⟨_, hinc_u⟩ := hsel_inc idx hs
      have hinc_v : G[idx].u = v.val ∨ G[idx].v = v.val := by
        rcases hp with ⟨_, huv⟩ | ⟨_, huv⟩ <;> simp [huv]
      have hmem_u : ∃ x ∈ halves' u.val, nm' (b.halfEdgeIdxBase + x) = idx := by
        have hidx_H' : idx ∈ H' := hperm.mem_iff.mpr (List.mem_append_right _ hs)
        rcases hinc_u with hu | hv
        · refine ⟨2 * idx + 1, (hinv'.half_spec u.val u.isLt _).mpr ⟨idx, hidx_H', hlt, ?_⟩,
            (hinv'.edge_tables idx hlt).2.2.2.1⟩
          simp [List.getD_eq_getElem?_getD, hlt] at hu
          exact Or.inl ⟨rfl, hu⟩
        · refine ⟨2 * idx + 2, (hinv'.half_spec u.val u.isLt _).mpr ⟨idx, hidx_H', hlt, ?_⟩,
            (hinv'.edge_tables idx hlt).2.2.2.2⟩
          simp [List.getD_eq_getElem?_getD, hlt] at hv
          exact Or.inr ⟨rfl, hv⟩
      obtain ⟨x, hx, hnm_x⟩ := hmem_u
      have hbad := hnot_new x hx
      rw [hnm_x] at hbad
      simp [List.getD_eq_getElem?_getD, hlt] at hbad
      rcases hinc_v with h1 | h2 <;> [exact hbad.1 h1; exact hbad.2 h2]
  · rintro ⟨idx, hmem, hlt, hp⟩
    have hnot_u : (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ u.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ u.val := by
      have hinc_v : G[idx].u = v.val ∨ G[idx].v = v.val := by
        rcases hp with ⟨_, huv⟩ | ⟨_, huv⟩ <;> simp [huv]
      constructor <;> intro hu
      · have hx : 2 * idx + 1 ∈ halves u.val := (hinv.half_spec u.val u.isLt _).mpr
          ⟨idx, hmem, hlt, Or.inl ⟨rfl, by simp [List.getD_eq_getElem?_getD, hlt] at hu; exact hu⟩⟩
        have hbad := hnot_old _ hx
        rw [(hinv.edge_tables idx hlt).2.2.2.1] at hbad
        simp [List.getD_eq_getElem?_getD, hlt] at hbad
        rcases hinc_v with h1 | h2 <;> [exact hbad.1 h1; exact hbad.2 h2]
      · have hx : 2 * idx + 2 ∈ halves u.val := (hinv.half_spec u.val u.isLt _).mpr
          ⟨idx, hmem, hlt, Or.inr ⟨rfl, by simp [List.getD_eq_getElem?_getD, hlt] at hu; exact hu⟩⟩
        have hbad := hnot_old _ hx
        rw [(hinv.edge_tables idx hlt).2.2.2.2] at hbad
        simp [List.getD_eq_getElem?_getD, hlt] at hbad
        rcases hinc_v with h1 | h2 <;> [exact hbad.1 h1; exact hbad.2 h2]
    have hrem_mem : idx ∈ H_rem :=
      hrem_perm.mem_iff.mpr (List.mem_filter.mpr ⟨hmem, decide_eq_true hnot_u⟩)
    exact ⟨idx, hperm.mem_iff.mpr (List.mem_append_left _ hrem_mem), hlt, hp⟩

end AdaptiveRefresh.Main.RAMImplementation


