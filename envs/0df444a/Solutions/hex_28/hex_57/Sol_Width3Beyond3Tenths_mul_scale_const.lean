-- Prove2me | solution 1 for Width3Beyond3Tenths.mul_scale_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:24:29.81625+00:00
-- url     : https://prove2.me/submissions/29b97a28-0c61-47d1-b217-d90174844fe7

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by
  rw [Int.mul_assoc k1 x (k2 * y), Int.mul_comm x (k2 * y), Int.mul_assoc k2 y x,
      ← Int.mul_assoc k1 k2 (y * x), Int.mul_comm y x]
