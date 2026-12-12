-- Prove2me | solution 2 for OV82.sumRange_mod2_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:45:06.462234+00:00
-- url     : https://prove2.me/submissions/d90cb432-e2d7-45b8-b512-58e339d8ace3

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (f g : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → f k % 2 = g k % 2) : sumRange f m % 2 = sumRange g m % 2 := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h (m + 1) (Nat.le_refl _)
    omega
