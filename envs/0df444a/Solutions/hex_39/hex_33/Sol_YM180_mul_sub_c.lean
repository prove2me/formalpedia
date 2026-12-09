-- Prove2me | solution 1 for YM180.mul_sub_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:39:06.098414+00:00
-- url     : https://prove2.me/submissions/9cf46eae-ac2b-4efa-9ab9-8fc5c6eeab2f

import Theorems.hex_03.hex_e8.Thm_YM180_sub_add_cancel_c

open YM180

theorem solution (c n m : Nat) (h : m ≤ n) : c * (n - m) + c * m = c * n := by
  rw [← Nat.mul_add c (n - m) m, sub_add_cancel_c n m h]
