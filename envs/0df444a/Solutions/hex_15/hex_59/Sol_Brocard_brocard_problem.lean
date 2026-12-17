-- Prove2me | solution 1 for Brocard.brocard_problem
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:34.154009+00:00
-- url     : https://prove2.me/submissions/09486408-b190-4c99-bf2a-4a65edc728aa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_36.hex_45.Thm_Brocard_large_solution_bound
import Theorems.hex_b3.hex_88.Thm_Brocard_berndt_galway_search

theorem solution :
    {p : ℕ × ℕ | Nat.factorial p.1 + 1 = p.2 ^ 2} = {(4, 5), (5, 11), (7, 71)} := by
  ext ⟨n, m⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hn : n < 10 ^ 9 :=
      lt_of_lt_of_le (Brocard.large_solution_bound n m h) (by norm_num)
    rcases Brocard.berndt_galway_search n m hn h with rfl | rfl | rfl
    · -- 4! + 1 = 25 = m², so m = 5
      have hm : m ^ 2 = 5 ^ 2 := by rw [← h]; decide
      exact Or.inl ⟨rfl, Nat.pow_left_injective (by norm_num) hm⟩
    · have hm : m ^ 2 = 11 ^ 2 := by rw [← h]; decide
      exact Or.inr (Or.inl ⟨rfl, Nat.pow_left_injective (by norm_num) hm⟩)
    · have hm : m ^ 2 = 71 ^ 2 := by rw [← h]; decide
      exact Or.inr (Or.inr ⟨rfl, Nat.pow_left_injective (by norm_num) hm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
