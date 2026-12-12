-- Prove2me | solution 2 for OV82.sumRange_bool_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:46:57.06974+00:00
-- url     : https://prove2.me/submissions/16734db9-884c-4f6d-bd54-8feb821e8d87

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) :
    0 ≤ sumRange g m ∧ sumRange g m ≤ (m : Int) + 1 := by
  induction m with
  | zero =>
    simp only [sumRange]
    rcases hbool 0 (Nat.le_refl 0) with h | h <;> omega
  | succ m ih =>
    simp only [sumRange]
    have ⟨hlo, hhi⟩ := ih (fun k hk => hbool k (by omega))
    rcases hbool (m + 1) (Nat.le_refl _) with h | h <;> omega
