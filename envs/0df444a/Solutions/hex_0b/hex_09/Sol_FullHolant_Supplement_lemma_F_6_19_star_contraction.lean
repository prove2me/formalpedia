-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_19_star_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:39:13.940201+00:00
-- url     : https://prove2.me/submissions/7488cc0c-ca6c-45df-a5d4-e7d7bf818822

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (F : (Fin 6 → Bool) → ℂ) (s : ℂ)
    (hsupp : ∀ x, F x ≠ 0 → x ∈ ({![false, false, false, false, false, false],
      ![false, false, false, false, true, true], ![false, false, true, true, false, false],
      ![true, true, false, false, true, true], ![true, true, true, true, false, false],
      ![true, true, true, true, true, true]} : Finset (Fin 6 → Bool)))
    (y : Fin 4 → Bool) :
    F ![y 0, y 1, false, y 2, false, y 3] - s * F ![y 0, y 1, true, y 2, true, y 3] =
      (if y = ![false, false, false, false] then F ![false, false, false, false, false, false]
        else 0) -
      s * (if y = ![true, true, true, true] then F ![true, true, true, true, true, true] else 0) := by
  have hF : ∀ x, F x = if x ∈ ({![false, false, false, false, false, false],
      ![false, false, false, false, true, true], ![false, false, true, true, false, false],
      ![true, true, false, false, true, true], ![true, true, true, true, false, false],
      ![true, true, true, true, true, true]} : Finset (Fin 6 → Bool)) then F x else 0 := by
    intro x
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hsupp x h')
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Bool, y = ![a, b, c, d] :=
    ⟨y 0, y 1, y 2, y 3, by ext i; fin_cases i <;> rfl⟩
  rw [hF ![_, _, false, _, false, _], hF ![_, _, true, _, true, _]]
  cases a <;> cases b <;> cases c <;> cases d <;> simp (config := {decide := true})
