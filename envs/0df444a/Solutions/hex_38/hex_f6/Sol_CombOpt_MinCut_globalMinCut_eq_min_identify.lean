-- Prove2me | solution 1 for CombOpt.MinCut.globalMinCut_eq_min_identify
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:12:38.84864+00:00
-- url     : https://prove2.me/submissions/4b7ac8f9-d360-45bb-a918-ba24b47b0002

import Mathlib
import Definitions.hex_f3.hex_1e.Def_CombOpt_MinCut_CapGraph
import Definitions.hex_c7.hex_a3.Def_CombOpt_MinCut_CapGraph_delta
import Definitions.hex_73.hex_ef.Def_CombOpt_MinCut_Separates
import Definitions.hex_f2.hex_3d.Def_CombOpt_MinCut_CapGraph_identify
import Definitions.hex_0d.hex_1a.Def_CombOpt_MinCut_CapGraph_minCutValue
import Definitions.hex_03.hex_24.Def_CombOpt_MinCut_CapGraph_globalMinCut

/-!
Informal proof. Write `F(S) = u(δ_G(S))` and `f : V → V(G_vw)` for the map sending `v, w` to the
new node `x`. Key lemma (Proposition 3.35): `δ_G(f⁻¹ S') = δ_{G_vw}(S')` as edge sets of `G`, so
`u(δ_G(f⁻¹ S')) = u(δ_{G_vw}(S'))`; and for `S` not separating `v, w`, `S = f⁻¹ S'` with
`S' = g⁻¹ S` (`g x = v`).
(≤) Every separating `S` is nonempty and proper, so `λ(G) ≤ λ(G; v, w)`. For nonempty proper
`S'` of `G_vw`, `f⁻¹ S'` is nonempty and proper because `f` is onto, so `λ(G) ≤ F(f⁻¹ S') =
u(δ_{G_vw}(S'))`, hence `λ(G) ≤ λ(G_vw)`.
(≥) Let `S` be nonempty and proper. If it separates `v, w`, then `min ≤ λ(G; v, w) ≤ F(S)`.
Otherwise `S = f⁻¹ S'`; `S'` is nonempty (else `f⁻¹ S' = ∅`) and proper (else `f⁻¹ S' = V`), so
`min ≤ λ(G_vw) ≤ u(δ_{G_vw}(S')) = F(S)`.
-/

open CombOpt.MinCut

open Classical in
theorem mincut_delta_preimage {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E) (v w : V)
    (S' : Finset (Option {a : V // a ≠ v ∧ a ≠ w})) :
    G.delta (Finset.univ.filter fun a =>
        (if h : a ≠ v ∧ a ≠ w then some ⟨a, h⟩ else none) ∈ S') =
      ((G.identify v w).delta S').map (Function.Embedding.subtype _) := by
  ext e
  simp [CapGraph.delta, CapGraph.identify, Sym2.mem_map]
  intro x hx hxS y hy hyS
  by_contra hno
  push Not at hno
  have hx' : ¬ (x ≠ v ∧ x ≠ w) := fun h => h.2 (hno x hx h.1)
  have hy' : ¬ (y ≠ v ∧ y ≠ w) := fun h => h.2 (hno y hy h.1)
  simp only [ne_eq] at hx' hy'
  rw [dif_neg hx'] at hxS
  rw [dif_neg hy'] at hyS
  exact hyS hxS

open Classical in
theorem mincut_preimage_back {V : Type*} [Fintype V] (v w : V) (S : Finset V)
    (hS : ¬ Separates S v w) :
    (Finset.univ.filter fun a =>
        (if h : a ≠ v ∧ a ≠ w then some ⟨a, h⟩ else none) ∈
          (Finset.univ.filter fun x : Option {a : V // a ≠ v ∧ a ≠ w} => x.elim v (·.1) ∈ S)) =
      S := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : a ≠ v ∧ a ≠ w
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    simp only [Option.elim_none]
    simp only [Separates, xor_iff_not_iff, not_not] at hS
    simp only [ne_eq, not_and_or, not_not] at h
    rcases h with rfl | rfl
    · exact Iff.rfl
    · exact hS

open Classical in
theorem mincut_uSum_identify {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E) (v w : V)
    (S' : Finset (Option {a : V // a ≠ v ∧ a ≠ w})) :
    G.uSum (G.delta (Finset.univ.filter fun a =>
        (if h : a ≠ v ∧ a ≠ w then some ⟨a, h⟩ else none) ∈ S')) =
      (G.identify v w).uSum ((G.identify v w).delta S') := by
  rw [mincut_delta_preimage G v w S']
  simp only [CapGraph.uSum, Finset.sum_map]
  rfl

open Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : CapGraph V E)
    (v w : V) (hvw : v ≠ w) :
    G.globalMinCut = min (G.identify v w).globalMinCut (G.minCutValue v w) := by
  have hfsurj : ∀ x : Option {a : V // a ≠ v ∧ a ≠ w},
      ∃ a, (if h : a ≠ v ∧ a ≠ w then some ⟨a, h⟩ else none) = x := by
    intro x
    cases x with
    | none => exact ⟨v, by simp⟩
    | some b => exact ⟨b.1, by simp [b.2.1, b.2.2]⟩
  apply le_antisymm
  · apply le_min
    · apply Finset.le_inf
      intro S' hS'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      obtain ⟨⟨x, hx⟩, hne⟩ := hS'
      rw [← mincut_uSum_identify G v w S']
      apply Finset.inf_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨a, ha⟩ := hfsurj x
      obtain ⟨y, hy⟩ : ∃ y, y ∉ S' := by
        by_contra h
        push Not at h
        exact hne (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨b, hb⟩ := hfsurj y
      refine ⟨⟨a, ?_⟩, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ha]; exact hx
      · rw [Ne, Finset.eq_univ_iff_forall]
        push Not
        refine ⟨b, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hb]; exact hy
    · apply Finset.inf_mono
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      unfold Separates Xor at hS
      rcases hS with ⟨hv, hw⟩ | ⟨hw, hv⟩
      · exact ⟨⟨v, hv⟩, fun h => hw (h ▸ Finset.mem_univ w)⟩
      · exact ⟨⟨w, hw⟩, fun h => hv (h ▸ Finset.mem_univ v)⟩
  · apply Finset.le_inf
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hSne, hSu⟩ := hS
    by_cases hsep : Separates S v w
    · exact min_le_of_right_le (Finset.inf_le (by simp [hsep]))
    · apply min_le_of_left_le
      set S' : Finset (Option {a : V // a ≠ v ∧ a ≠ w}) :=
        Finset.univ.filter fun x => x.elim v (·.1) ∈ S with hS'
      have hback := mincut_preimage_back v w S hsep
      rw [← hS'] at hback
      have key := mincut_uSum_identify G v w S'
      rw [hback] at key
      rw [key]
      apply Finset.inf_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [h] at hback
        simp at hback
        exact hSne.ne_empty hback.symm
      · intro h
        rw [h] at hback
        simp at hback
        exact hSu hback.symm
