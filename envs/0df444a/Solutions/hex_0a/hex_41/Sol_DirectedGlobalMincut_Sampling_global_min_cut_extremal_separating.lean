-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_min_cut_extremal_separating
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:17.317755+00:00
-- url     : https://prove2.me/submissions/3f9d379e-1999-4f65-92df-ee8d35d6a937

import Mathlib
import Theorems.hex_4d.hex_33.Thm_DirectedGlobalMincut_Sampling_global_min_cuts_uncross

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (X : Finset (Fin n)) (hX : X.Nonempty) (u : Fin n)
    (hex : ∃ S, IsMinimumCut G w S ∧ X ⊆ S ∧ u ∉ S) :
    ∃ S₀ S₁, (IsMinimumCut G w S₀ ∧ X ⊆ S₀ ∧ u ∉ S₀) ∧ (IsMinimumCut G w S₁ ∧ X ⊆ S₁ ∧ u ∉ S₁) ∧
      ∀ S, IsMinimumCut G w S → X ⊆ S → u ∉ S → S₀ ⊆ S ∧ S ⊆ S₁ := by
  obtain ⟨v, hvX⟩ := hX
  set C := Finset.univ.filter
    (fun S : Finset (Fin n) => IsMinimumCut G w S ∧ X ⊆ S ∧ u ∉ S) with hC
  let P : Finset (Fin n) → Prop := fun Y => Y = Finset.univ ∨ (IsMinimumCut G w Y ∧ X ⊆ Y ∧ u ∉ Y)
  let Q : Finset (Fin n) → Prop := fun Y => Y = ∅ ∨ (IsMinimumCut G w Y ∧ X ⊆ Y ∧ u ∉ Y)
  have hnu : ∀ a b : Finset (Fin n), u ∉ a → u ∉ b → a ∪ b ≠ Finset.univ := by
    intro a b ha hb h
    have : u ∈ a ∪ b := h ▸ Finset.mem_univ u
    rcases Finset.mem_union.1 this with h' | h'
    · exact ha h'
    · exact hb h'
  have hP : P (C.inf id) := by
    apply Finset.inf_induction
    · exact Or.inl rfl
    · intro a ha b hb
      rcases ha with ha | ha
      · rw [ha]; simpa using hb
      rcases hb with hb | hb
      · rw [hb]; simpa using Or.inr ha
      right
      have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨ha.2.1 hvX, hb.2.1 hvX⟩
      exact ⟨(global_min_cuts_uncross G w hw a b ha.1 hb.1 ⟨v, hv⟩
          (hnu a b ha.2.2 hb.2.2)).1,
        Finset.subset_inter ha.2.1 hb.2.1, fun h => ha.2.2 (Finset.mem_inter.1 h).1⟩
    · intro b hb
      exact Or.inr (Finset.mem_filter.1 hb).2
  have hQ : Q (C.sup id) := by
    apply Finset.sup_induction
    · exact Or.inl rfl
    · intro a ha b hb
      rcases ha with ha | ha
      · rw [ha]; simpa using hb
      rcases hb with hb | hb
      · rw [hb]; simpa using Or.inr ha
      right
      have hv : v ∈ a ∩ b := Finset.mem_inter.2 ⟨ha.2.1 hvX, hb.2.1 hvX⟩
      refine ⟨(global_min_cuts_uncross G w hw a b ha.1 hb.1 ⟨v, hv⟩
          (hnu a b ha.2.2 hb.2.2)).2, ha.2.1.trans Finset.subset_union_left, ?_⟩
      intro h
      rcases Finset.mem_union.1 h with h' | h'
      · exact ha.2.2 h'
      · exact hb.2.2 h'
    · intro b hb
      exact Or.inr (Finset.mem_filter.1 hb).2
  obtain ⟨S, hS1, hS2, hS3⟩ := hex
  have hSC : S ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS1, hS2, hS3⟩
  have hle : C.inf id ⊆ S := Finset.inf_le (f := id) hSC
  have hge : S ⊆ C.sup id := Finset.le_sup (f := id) hSC
  have hP' : IsMinimumCut G w (C.inf id) ∧ X ⊆ C.inf id ∧ u ∉ C.inf id := by
    rcases hP with hP | hP
    · exfalso; rw [hP] at hle; exact hS3 (hle (Finset.mem_univ u))
    · exact hP
  have hQ' : IsMinimumCut G w (C.sup id) ∧ X ⊆ C.sup id ∧ u ∉ C.sup id := by
    rcases hQ with hQ | hQ
    · exfalso; rw [hQ] at hge; exact absurd (hge (hS2 hvX)) (Finset.notMem_empty v)
    · exact hQ
  refine ⟨C.inf id, C.sup id, hP', hQ', fun S' h1 h2 h3 => ?_⟩
  have hS'C : S' ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩
  exact ⟨Finset.inf_le (f := id) hS'C, Finset.le_sup (f := id) hS'C⟩
