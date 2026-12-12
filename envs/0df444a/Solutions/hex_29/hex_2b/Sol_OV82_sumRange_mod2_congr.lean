-- Prove2me | solution 1 for OV82.sumRange_mod2_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:44:30.774214+00:00
-- url     : https://prove2.me/submissions/280b6338-81a7-4f08-9243-8fc7ba153498

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82
theorem solution (f g : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → f k % 2 = g k % 2) : sumRange f m % 2 = sumRange g m % 2 := by
  induction m with
  | zero => simpa [sumRange] using h 0 le_rfl
  | succ m ih =>
    have := ih fun k hk => h k (by omega)
    have h2 := h (m+1) le_rfl
    simp only [sumRange]; omega
