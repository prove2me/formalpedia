-- Prove2me | solution 1 for OV82.sumRange_dvd_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:44:10.962134+00:00
-- url     : https://prove2.me/submissions/41268e31-b0ec-46f8-80de-a880ae5840dc

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82
theorem solution (p : Nat) (f : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → (p : Int) ∣ f k) : (p : Int) ∣ sumRange f m := by
  induction m with
  | zero => simpa [sumRange] using h 0 le_rfl
  | succ m ih =>
    simp only [sumRange]
    exact dvd_add (ih fun k hk => h k (by omega)) (h _ le_rfl)
