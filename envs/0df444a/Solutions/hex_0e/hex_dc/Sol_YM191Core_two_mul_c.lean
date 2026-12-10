-- Prove2me | solution 1 for YM191Core.two_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:34:54.693989+00:00
-- url     : https://prove2.me/submissions/4a388962-66ff-4a0b-b364-a9a9189bf3c4

import Theorems.hex_67.hex_ef.Thm_YM191Core_right_distrib_c
import Theorems.hex_60.hex_a0.Thm_YM191Core_succ_mul_c
import Theorems.hex_d0.hex_3e.Thm_YM191Core_zero_add_c
import Theorems.hex_9b.hex_fe.Thm_YM191Core_zero_mul_c

open YM191Core

theorem solution (z : Nat) : 2 * z = z + z := by
  calc 2 * z = 1 * z + 1 * z := right_distrib_c 1 1 z
    _ = z + z := by rw [succ_mul_c, zero_mul_c, zero_add_c]
