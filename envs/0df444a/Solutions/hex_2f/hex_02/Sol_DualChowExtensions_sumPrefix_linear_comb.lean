-- Prove2me | solution 1 for DualChowExtensions.sumPrefix_linear_comb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:11:44.339727+00:00
-- url     : https://prove2.me/submissions/3c39dc1c-eefd-4027-bb4f-fba2504bb465

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (a b : Int) (f g : Nat → Int) (n : Nat) :
    a * sumPrefix f n + b * sumPrefix g n = sumPrefix (fun k => a * f k + b * g k) n := by
  induction n with
  | zero =>
    change a * 0 + b * 0 = 0
    rw [Int.mul_zero, Int.mul_zero]
    rfl
  | succ m ih =>
    change a * (sumPrefix f m + f m) + b * (sumPrefix g m + g m)
           = sumPrefix (fun k => a * f k + b * g k) m + (a * f m + b * g m)
    rw [Int.mul_add, Int.mul_add]
    omega
