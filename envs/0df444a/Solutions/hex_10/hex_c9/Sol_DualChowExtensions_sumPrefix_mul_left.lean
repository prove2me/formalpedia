-- Prove2me | solution 1 for DualChowExtensions.sumPrefix_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:11:32.805053+00:00
-- url     : https://prove2.me/submissions/93f2c2fd-28dc-42cc-bcc7-03ccc929c064

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (c : Int) (f : Nat → Int) (n : Nat) :
    c * sumPrefix f n = sumPrefix (fun k => c * f k) n := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ m ih =>
    change c * (sumPrefix f m + f m) = sumPrefix (fun k => c * f k) m + c * f m
    rw [Int.mul_add, ih]
