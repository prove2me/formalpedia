-- Prove2me | solution 1 for NudgeCongestion.prefix_maximal_implies_lex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:05:26.109488+00:00
-- url     : https://prove2.me/submissions/7b87b04a-fa8c-46f3-b787-39f04a313150

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

open NudgeCongestion Finset in
theorem solution {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (Xs : Finset (S × J))
    (h : PrefixMaximal Z C Xs) : LexMaxCoverage Z C Xs := by
  rintro ⟨X, hX, k, hlt, heq⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Cov 0 is the number of all students
    have h0 : ∀ Y : Finset (S × J), Cov 0 Y = Fintype.card S := by
      intro Y; unfold Cov; simp [Finset.filter_true_of_mem]
    rw [h0, h0] at hlt; exact lt_irrefl _ hlt
  · have hp := h X hX k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)] at hp
    have : ∑ r ∈ Icc 1 m, Cov r X = ∑ r ∈ Icc 1 m, Cov r Xs :=
      Finset.sum_congr rfl fun r hr => heq r (by simp at hr; omega)
    omega
