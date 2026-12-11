-- Prove2me | solution 1 for FeldmanNissan2026.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:57:47.548209+00:00
-- url     : https://prove2.me/submissions/9bd043e9-fbb4-4247-bbb3-d78d65ca2e21

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

open FeldmanNissan2026

theorem solution (r : ℕ) (adj : Fin r → Fin r → Prop) (h : ∃ a, ∀ b, adj a b) :
    ∃ Bm : Finset (Fin r), Bm.Nonempty ∧ ∃ f : Fin r → Fin r, Set.InjOn f Bm ∧
      (∀ b ∈ Bm, adj (f b) b) ∧ ∀ a, (∃ b ∈ Bm, adj a b) ↔ a ∈ Bm.image f := by
  classical
  obtain ⟨a0, ha0⟩ := h
  -- `N B` is the neighbourhood of a set `B` of right vertices.
  let N : Finset (Fin r) → Finset (Fin r) :=
    fun B => Finset.univ.filter (fun a => ∃ b ∈ B, adj a b)
  have hN : ∀ B a, a ∈ N B ↔ ∃ b ∈ B, adj a b := by
    intro B a; simp [N]
  have hNmono : ∀ B B', B ⊆ B' → N B ⊆ N B' := by
    intro B B' hBB a ha
    rw [hN] at ha ⊢
    obtain ⟨b, hb, hab⟩ := ha
    exact ⟨b, hBB hb, hab⟩
  have ha0N : ∀ B : Finset (Fin r), B.Nonempty → a0 ∈ N B := by
    rintro B ⟨b, hb⟩
    rw [hN]
    exact ⟨b, hb, ha0 b⟩
  -- `P B`: `B` is nonempty and violates the strict Hall condition.
  let P : Finset (Fin r) → Prop := fun B => B.Nonempty ∧ (N B).card ≤ B.card
  have hPuniv : P Finset.univ :=
    ⟨⟨a0, Finset.mem_univ _⟩, Finset.card_le_card (Finset.subset_univ _)⟩
  obtain ⟨Bm, hBm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨Finset.univ, by simp [hPuniv]⟩
  have hPBm : P Bm := (Finset.mem_filter.1 hBm).2
  have hmin' : ∀ B : Finset (Fin r), B.Nonempty → B.card < Bm.card → B.card < (N B).card := by
    intro B hB hlt
    by_contra hcon
    have hPB : P B := ⟨hB, not_lt.1 hcon⟩
    have := hmin B (by simp [hPB])
    omega
  -- `|Bm| ≤ |N Bm|`.
  have hBmN : Bm.card ≤ (N Bm).card := by
    obtain ⟨b, hb⟩ := hPBm.1
    have h4 := Finset.card_erase_of_mem hb
    by_cases h1 : (Bm.erase b).Nonempty
    · have hlt : (Bm.erase b).card < Bm.card := Finset.card_erase_lt_of_mem hb
      have h2 := hmin' _ h1 hlt
      have h3 := Finset.card_le_card (hNmono _ _ (Finset.erase_subset b Bm))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      rw [h1, Finset.card_empty] at h4
      have hpos : 0 < (N Bm).card := Finset.card_pos.2 ⟨a0, ha0N Bm hPBm.1⟩
      omega
  -- Hall's condition for the vertices of `Bm`.
  have hall : ∀ s : Finset {b // b ∈ Bm},
      s.card ≤ (s.biUnion (fun b => Finset.univ.filter (fun a => adj a b.1))).card := by
    intro s
    have hNs : s.biUnion (fun b => Finset.univ.filter (fun a => adj a b.1)) =
        N (s.map (Function.Embedding.subtype _)) := by
      ext a
      rw [hN]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨b, hb, hab⟩
        exact ⟨b.1, ⟨b, hb, rfl⟩, hab⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, hab⟩
        exact ⟨b, hb, hab⟩
    rw [hNs]
    have hcard : (s.map (Function.Embedding.subtype _)).card = s.card := Finset.card_map _
    have hsub : s.map (Function.Embedding.subtype _) ⊆ Bm := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨b, _, rfl⟩ := hx
      exact b.2
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs; simp
    · have hne : (s.map (Function.Embedding.subtype _)).Nonempty := by simpa using hs
      rcases (Finset.card_le_card hsub).lt_or_eq with hlt | heq
      · have := hmin' _ hne hlt
        omega
      · have hEq : s.map (Function.Embedding.subtype _) = Bm :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [hEq]
        omega
  obtain ⟨f', hf'inj, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
  let f : Fin r → Fin r := fun b => if hb : b ∈ Bm then f' ⟨b, hb⟩ else b
  have hfval : ∀ b (hb : b ∈ Bm), f b = f' ⟨b, hb⟩ := by
    intro b hb
    simp only [f, dif_pos hb]
  have hinj : Set.InjOn f Bm := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rw [hfval x hx, hfval y hy] at hxy
    exact congrArg Subtype.val (hf'inj hxy)
  have hadj : ∀ b ∈ Bm, adj (f b) b := by
    intro b hb
    rw [hfval b hb]
    have := hf' ⟨b, hb⟩
    simpa using this
  have himg : Bm.image f = N Bm := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      rw [hN]
      exact ⟨b, hb, hadj b hb⟩
    · rw [Finset.card_image_of_injOn hinj]
      exact hPBm.2
  refine ⟨Bm, hPBm.1, f, hinj, hadj, ?_⟩
  intro a
  rw [himg, hN]
