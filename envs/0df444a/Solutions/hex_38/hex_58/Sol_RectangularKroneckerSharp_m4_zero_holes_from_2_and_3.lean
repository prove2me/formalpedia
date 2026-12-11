-- Prove2me | solution 1 for RectangularKroneckerSharp.m4_zero_holes_from_2_and_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:57:51.579227+00:00
-- url     : https://prove2.me/submissions/1beb28e6-9b99-4e20-ae4b-606f95a9f7f3

import Mathlib.Tactic

theorem solution (S : Nat → Prop)
    (hadd : ∀ a b, S a → S b → S (a + b))
    (h2 : S 2) (h3 : S 3) :
    ∀ n, 2 ≤ n → S n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with h | h | h
    · subst h; exact h2
    · subst h; exact h3
    · have := ih (n - 2) (by omega) (by omega)
      have := hadd _ _ this h2
      rwa [Nat.sub_add_cancel (by omega)] at this
