-- Prove2me | solution 1 for MindUpload.BurstRobust.robustBinaryIdentificationAfterBurst
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:48:57.618258+00:00
-- url     : https://prove2.me/submissions/82689575-425b-4bb3-adb7-bfe9d18f5412

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union

open Finset

def diff {I : Type*} (s : Finset I) (x y : I → Bool) : Finset I :=
  s.filter (fun i => x i ≠ y i)

theorem solution
    {N : ℕ} (x y : Fin N → Bool) (L e f : ℕ) :
    (∀ start : ℕ, start ≤ N → ¬ ∃ w : Fin N → Bool,
      (diff (univ.filter fun i : Fin N => i.val < start ∨ start + L ≤ i.val) x w).card ≤ e ∧
      (diff (univ.filter fun i : Fin N => i.val < start ∨ start + L ≤ i.val) y w).card ≤ f) ↔
    (∀ start : ℕ, start ≤ N →
      e + f < (diff (univ.filter fun i : Fin N => i.val < start ∨ start + L ≤ i.val) x y).card) := by
  -- It suffices to prove the equivalence for one fixed observed set `S`.
  have key : ∀ S : Finset (Fin N),
      (¬ ∃ w : Fin N → Bool, (diff S x w).card ≤ e ∧ (diff S y w).card ≤ f) ↔
        e + f < (diff S x y).card := by
    intro S
    have hmem : ∀ a b : Fin N → Bool, ∀ i : Fin N,
        i ∈ diff S a b ↔ i ∈ S ∧ a i ≠ b i := by
      intro a b i
      simp [diff]
    constructor
    · -- If the number of disagreements is at most `e + f`, split the
      -- disagreement set between the two error budgets.
      intro hno
      by_contra hlt
      push_neg at hlt
      apply hno
      obtain ⟨T, hTD, hTcard⟩ :=
        Finset.exists_subset_card_eq (s := diff S x y) (n := min e (diff S x y).card)
          (min_le_right e (diff S x y).card)
      refine ⟨fun i => if i ∈ T then y i else x i, ?_, ?_⟩
      · have heq : diff S x (fun i => if i ∈ T then y i else x i) = T := by
          ext i
          rw [hmem]
          constructor
          · rintro ⟨-, hne⟩
            by_contra hiT
            simp [hiT] at hne
          · intro hiT
            have hiD : i ∈ diff S x y := hTD hiT
            rw [hmem] at hiD
            refine ⟨hiD.1, ?_⟩
            simp [hiT, hiD.2]
        rw [heq, hTcard]
        exact min_le_left e (diff S x y).card
      · have heq : diff S y (fun i => if i ∈ T then y i else x i) =
            diff S x y \ T := by
          ext i
          rw [hmem, mem_sdiff]
          constructor
          · rintro ⟨hiS, hne⟩
            have hiT : i ∉ T := by
              intro hiT
              simp [hiT] at hne
            refine ⟨?_, hiT⟩
            rw [hmem]
            refine ⟨hiS, ?_⟩
            simp [hiT] at hne
            exact fun h => hne h.symm
          · rintro ⟨hiD, hiT⟩
            rw [hmem] at hiD
            refine ⟨hiD.1, ?_⟩
            simp [hiT]
            exact fun h => hiD.2 h.symm
        rw [heq, card_sdiff_of_subset hTD, hTcard]
        omega
    · -- A common witness forces the triangle inequality for `diff`.
      intro hlt hcon
      obtain ⟨w, hx, hy⟩ := hcon
      have hsub : diff S x y ⊆ diff S x w ∪ diff S y w := by
        intro i hi
        rw [hmem] at hi
        rw [mem_union]
        by_cases h1 : x i ≠ w i
        · left
          rw [hmem]
          exact ⟨hi.1, h1⟩
        · right
          rw [hmem]
          refine ⟨hi.1, ?_⟩
          push_neg at h1
          intro hyw
          exact hi.2 (h1.trans hyw.symm)
      have hcard : (diff S x y).card ≤ (diff S x w).card + (diff S y w).card :=
        le_trans (card_le_card hsub) (card_union_le _ _)
      omega
  constructor
  · intro h start hs
    exact (key _).mp (h start hs)
  · intro h start hs
    exact (key _).mpr (h start hs)
