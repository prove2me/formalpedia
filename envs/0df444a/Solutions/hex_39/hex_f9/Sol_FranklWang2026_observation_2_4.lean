-- Prove2me | solution 1 for FranklWang2026.observation_2_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:21:03.854827+00:00
-- url     : https://prove2.me/submissions/4fe6a893-dd85-42b0-a5d0-1cfce768acfa

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib
open FranklWang2026

open Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hcov : IsCovering F)
    (h4 : IsRUnion 4 F) :
    (∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 ≤ Fintype.card α) ∧
      (∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 = Fintype.card α →
        IsHole F (univ \ (A ∪ B)) ∧ (univ \ (A ∪ B)).card = 3) := by
  classical
  have key : ∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F, (univ \ (A ∪ B ∪ D)).card ≤ 1 → False := by
    intro A hA B hB D hD hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · have hU : A ∪ B ∪ D = univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact Finset.eq_univ_of_forall (fun x => h0 (Finset.mem_univ x))
      apply h4 ({A, B, D} : Finset (Finset α))
      · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
      · simp
      · exact (Finset.card_le_three : ({A, B, D} : Finset (Finset α)).card ≤ 3).trans (by norm_num)
      · simp only [Finset.sup_insert, Finset.sup_singleton, id]
        rw [← hU, Finset.sup_eq_union, Finset.sup_eq_union, Finset.union_assoc]
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      obtain ⟨E, hE, hyE⟩ := hcov y
      have hU : A ∪ B ∪ D ∪ E = univ := by
        apply Finset.eq_univ_of_forall
        intro x
        by_cases hx : x ∈ A ∪ B ∪ D
        · exact Finset.mem_union_left _ hx
        · have : x ∈ univ \ (A ∪ B ∪ D) := by simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hx
          rw [hy, Finset.mem_singleton] at this
          subst this
          exact Finset.mem_union_right _ hyE
      apply h4 ({A, B, D, E} : Finset (Finset α))
      · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl <;> assumption
      · simp
      · exact (Finset.card_le_four : ({A, B, D, E} : Finset (Finset α)).card ≤ 4)
      · simp only [Finset.sup_insert, Finset.sup_singleton, id]
        rw [← hU]
        simp only [Finset.sup_eq_union, Finset.union_assoc]
  have hcard : ∀ X : Finset α, (univ \ X).card + X.card = Fintype.card α := by
    intro X
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
    have := Finset.card_le_univ X
    omega
  have part1 : ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 ≤ Fintype.card α := by
    intro A hA B hB
    by_contra hlt
    have hC := hcard (A ∪ B)
    by_cases hne : (univ \ (A ∪ B)).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨D, hD, hxD⟩ := hcov x
      apply key A hA B hB D hD
      have hsub : univ \ (A ∪ B ∪ D) ⊆ (univ \ (A ∪ B)).erase x := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
          Finset.mem_erase] at hz ⊢
        exact ⟨fun h => hz.2 (h ▸ hxD), hz.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx] at this
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply key A hA B hB A hA
      have : univ \ (A ∪ B ∪ A) = univ \ (A ∪ B) := by
        rw [Finset.union_comm (A ∪ B) A, ← Finset.union_assoc, Finset.union_self]
      rw [this, hne]
      simp
  refine ⟨part1, ?_⟩
  intro A hA B hB heq
  have hC := hcard (A ∪ B)
  have h3 : (univ \ (A ∪ B)).card = 3 := by omega
  refine ⟨⟨Finset.card_pos.mp (by omega), ?_⟩, h3⟩
  intro D hD
  by_contra hgt
  apply key A hA B hB D hD
  have e : univ \ (A ∪ B ∪ D) = (univ \ (A ∪ B)) \ D := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  have := Finset.card_sdiff_add_card_inter (univ \ (A ∪ B)) D
  rw [Finset.inter_comm] at hgt
  rw [e]
  omega


