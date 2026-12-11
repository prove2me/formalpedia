-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_rect_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:02:26.779205+00:00
-- url     : https://prove2.me/submissions/6847d306-cd77-4276-9ac4-4644c219996f

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (M N : Nat) (f : Nat → Nat → Rat) :
    sumN M (fun i => sumN N (fun j => f i j)) =
    sumN N (fun j => sumN M (fun i => f i j)) := by
  have add : ∀ (n : Nat) (f g : Nat → Rat), sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
    intro n f g
    induction n with
    | zero => simp [sumN]
    | succ k ih => simp only [sumN, ih]; ring
  induction M with
  | zero =>
    have : ∀ n, sumN n (fun _ => (0:Rat)) = 0 := by
      intro n; induction n with
      | zero => simp [sumN]
      | succ k ih => simp only [sumN, ih]; ring
    simp only [sumN]; rw [this]
  | succ k ih =>
    simp only [sumN]
    rw [ih, add]
