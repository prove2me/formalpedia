-- Prove2me | solution 2 for OV82.sumRange_dvd_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:46:45.884342+00:00
-- url     : https://prove2.me/submissions/29021140-7f0a-46e6-892f-278339ea3730

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (p : Nat) (f : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → (p : Int) ∣ f k) : (p : Int) ∣ sumRange f m := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sumRange]
    exact Int.dvd_add (ih (fun k hk => h k (by omega))) (h (m + 1) (Nat.le_refl _))
