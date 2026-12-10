-- Prove2me | solution 1 for YM187.my_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:31:25.66789+00:00
-- url     : https://prove2.me/submissions/ff4a9ad2-c54e-4c86-8db3-4b8de4047007

import Theorems.hex_62.hex_b9.Thm_YM187_my_add_mul
import Theorems.hex_49.hex_c3.Thm_YM187_my_one_mul
import Theorems.hex_8c.hex_bc.Thm_YM187_my_zero_mul

open YM187

theorem solution : ∀ a b : Nat, a * b = b * a
  | a, 0 => Eq.symm (my_zero_mul a)
  | a, b + 1 =>
    Eq.trans (congrArg (· + a) (solution a b))
      (Eq.trans (congrArg (b * a + ·) (Eq.symm (my_one_mul a)))
        (Eq.symm (my_add_mul b 1 a)))
