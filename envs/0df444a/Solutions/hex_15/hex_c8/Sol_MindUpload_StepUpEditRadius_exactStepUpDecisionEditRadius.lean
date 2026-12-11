-- Prove2me | solution 1 for MindUpload.StepUpEditRadius.exactStepUpDecisionEditRadius
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:00:48.13625+00:00
-- url     : https://prove2.me/submissions/62f28ca3-90df-4081-b4af-b44829797669

import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

open Finset

namespace DotStepUp

abbrev Profile (N B : ℕ) (C : ℕ → ℕ)
    (E : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  E ⊆ range N ∧ E.card ≤ B ∧ Monotone P ∧
  ∀ k, range (C k) \ E ⊆ P k ∧ P k ⊆ range (C k) ∪ E ∧ P k ⊆ range N

private theorem rangeSub {x y : ℕ} (h : x ≤ y) : range x ⊆ range y :=
  range_subset_range.mpr h

private theorem diffCard (x y : ℕ) : (range x \ range y).card = x - y := by
  by_cases h : y ≤ x
  · simpa only [card_range] using card_sdiff_of_subset (rangeSub h)
  · have hs : range x ⊆ range y := rangeSub (by omega)
    rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty]
    omega

theorem main (N B r : ℕ) (C : ℕ → ℕ)
    (hr : 0 < r) (hC : Monotone C) (hCN : ∀ k, C k ≤ N) :
    ((∃ E P, Profile N B C E P ∧ ∀ k, r ≤ k → k ≤ N → (P k).card < k) ↔
      (∀ k, r ≤ k → k ≤ N → C k < k+B)) ∧
    ((∃ E P, Profile N B C E P ∧ ∃ k, r ≤ k ∧ k ≤ N ∧ k ≤ (P k).card) ↔
      (∃ k, r ≤ k ∧ k ≤ N ∧ k ≤ C k+B)) := by
  constructor
  · constructor
    · rintro ⟨E, P, ⟨_, hB, _, hProfile⟩, hNo⟩ k hkr hkN
      have h₁ : C k ≤ (range (C k) \ E).card + E.card := by
        simpa only [card_range] using
          (card_le_card_sdiff_add_card (s := range (C k)) (t := E))
      have h₂ := card_le_card (hProfile k).1
      have h₃ := hNo k hkr hkN
      omega
    · intro hNo
      let u := min B N
      let E := range u
      let P := fun k => range (C k) \ E
      have huN : u ≤ N := min_le_right _ _
      have huB : u ≤ B := min_le_left _ _
      refine ⟨E, P, ⟨rangeSub huN, ?_, ?_, ?_⟩, ?_⟩
      · simpa [E] using huB
      · intro a b hab
        change range (C a) \ E ⊆ range (C b) \ E
        exact sdiff_subset_sdiff (rangeSub (hC hab)) (fun _ h => h)
      · intro k
        exact ⟨fun _ h => h,
          (sdiff_subset : range (C k) \ E ⊆ range (C k)).trans subset_union_left,
          (sdiff_subset : range (C k) \ E ⊆ range (C k)).trans (rangeSub (hCN k))⟩
      · intro k hkr hkN
        change (range (C k) \ range u).card < k
        rw [diffCard]
        have h₀ := hNo k hkr hkN
        have h₁ := hCN k
        by_cases hBN : B ≤ N
        · have hu : u = B := min_eq_left hBN
          omega
        · have hu : u = N := min_eq_right (by omega)
          omega
  · constructor
    · rintro ⟨E, P, ⟨_, hB, _, hP⟩, k, hkr, hkN, hk⟩
      refine ⟨k, hkr, hkN, ?_⟩
      have h₁ := card_le_card (hP k).2.1
      have h₂ : (range (C k) ∪ E).card ≤ C k + E.card := by
        simpa only [card_range] using card_union_le (range (C k)) E
      omega
    · rintro ⟨j, hjr, hjN, hbound⟩
      let E := range j \ range (C j)
      let P := fun k => range (C k) ∪ E
      have hEN : E ⊆ range N :=
        (sdiff_subset : range j \ range (C j) ⊆ range j).trans (rangeSub hjN)
      refine ⟨E, P, ⟨hEN, ?_, ?_, ?_⟩, j, hjr, hjN, ?_⟩
      · change (range j \ range (C j)).card ≤ B
        rw [diffCard]
        omega
      · intro a b hab
        change range (C a) ∪ E ⊆ range (C b) ∪ E
        exact union_subset_union (rangeSub (hC hab)) (fun _ h => h)
      · intro k
        exact ⟨(sdiff_subset : range (C k) \ E ⊆ range (C k)).trans subset_union_left,
          fun _ h => h, union_subset (rangeSub (hCN k)) hEN⟩
      · have hsub : range j ⊆ P j := by
          intro t ht
          change t ∈ range (C j) ∪ E
          by_cases ht' : t ∈ range (C j)
          · exact mem_union_left _ ht'
          · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, ht'⟩)
        simpa only [card_range] using card_le_card hsub
end DotStepUp

theorem solution (N B r : ℕ) (C : ℕ → ℕ)
    (hr : 0 < r) (_hrN : r ≤ N) (hC : Monotone C) (hCN : ∀ k, C k ≤ N) :
    ((∃ E P, DotStepUp.Profile N B C E P ∧ ∀ k, r ≤ k → k ≤ N → (P k).card < k) ↔
      (∀ k, r ≤ k → k ≤ N → C k < k+B)) ∧
    ((∃ E P, DotStepUp.Profile N B C E P ∧ ∃ k, r ≤ k ∧ k ≤ N ∧ k ≤ (P k).card) ↔
      (∃ k, r ≤ k ∧ k ≤ N ∧ k ≤ C k+B)) :=
  DotStepUp.main N B r C hr hC hCN
