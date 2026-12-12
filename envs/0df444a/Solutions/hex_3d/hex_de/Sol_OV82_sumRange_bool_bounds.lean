-- Prove2me | solution 1 for OV82.sumRange_bool_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:46:48.126116+00:00
-- url     : https://prove2.me/submissions/4964b721-71ff-4c6d-b91e-f4e89c7fe072

import Mathlib
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) :
    0 ≤ sumRange g m ∧ sumRange g m ≤ (m : Int) + 1 := by
  induction m with
  | zero => have := hbool 0 (Nat.le_refl _); simp [sumRange]; omega
  | succ n ih =>
    have h := ih (fun k hk => hbool k (by omega))
    have := hbool (n+1) (Nat.le_refl _)
    simp only [sumRange]; push_cast; omega
