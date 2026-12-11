-- Prove2me | solution 1 for YM190.mul_one_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:53:07.112561+00:00
-- url     : https://prove2.me/submissions/6855654e-5205-44fb-af93-f54ff6e17034

import Theorems.hex_9c.hex_07.Thm_YM190_zero_add_c

open YM190

theorem solution (a : Nat) : a * 1 = a := by
  change a * 0 + a = a
  exact zero_add_c a
