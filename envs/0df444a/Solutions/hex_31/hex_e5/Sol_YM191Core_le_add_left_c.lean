-- Prove2me | solution 1 for YM191Core.le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:31:36.674544+00:00
-- url     : https://prove2.me/submissions/bb7feb3c-9759-463c-9b7e-73535812fe5f

import Mathlib

theorem solution (a b : Nat) : b ≤ a + b := by
  omega
