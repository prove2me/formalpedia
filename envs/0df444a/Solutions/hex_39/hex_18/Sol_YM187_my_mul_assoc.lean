-- Prove2me | solution 1 for YM187.my_mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:30:52.620768+00:00
-- url     : https://prove2.me/submissions/420402f7-70fe-40cf-9f3e-a5b09bcc66f0

import Theorems.hex_79.hex_b1.Thm_YM187_my_mul_add

open YM187

theorem solution : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    Eq.trans (congrArg (· + a * b) (solution a b c))
      (Eq.symm (my_mul_add a (b * c) b))
