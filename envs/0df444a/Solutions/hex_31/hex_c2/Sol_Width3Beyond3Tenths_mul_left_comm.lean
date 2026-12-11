-- Prove2me | solution 1 for Width3Beyond3Tenths.mul_left_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:24:46.380615+00:00
-- url     : https://prove2.me/submissions/eb61fde4-2567-49f7-915a-c410a82d6fab

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]
