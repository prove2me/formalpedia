-- Prove2me | solution 1 for YM194Core.mul_two_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:57:58.830301+00:00
-- url     : https://prove2.me/submissions/7ae1fa9a-11e1-4c85-bfec-d99133803f70

import Theorems.hex_b2.hex_25.Thm_YM194Core_succ_mul_c
import Theorems.hex_82.hex_96.Thm_YM194Core_zero_add_c
import Theorems.hex_e2.hex_5e.Thm_YM194Core_zero_mul_c

open YM194Core

theorem solution (a : Nat) : 2 * a = a + a :=
  calc 2 * a
    _ = (1 + 1) * a := rfl
    _ = 1 * a + a := succ_mul_c 1 a
    _ = (0 * a + a) + a := congrArg (· + a) (succ_mul_c 0 a)
    _ = (0 + a) + a := congrArg (fun x => (x + a) + a) (zero_mul_c a)
    _ = a + a := congrArg (· + a) (zero_add_c a)
