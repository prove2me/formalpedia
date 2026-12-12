-- Prove2me | solution 1 for BraidLogConcavityCore.pick_case_one_axis
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:06:01.997812+00:00
-- url     : https://prove2.me/submissions/b8fd1189-cd37-4196-ac6a-16b7954fcc2b

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (k ak g : Int) (hg : 1 ≤ g) :
    k * ak ≤ (k - 1) * (ak - 1) + (ak - 1) + (k - 1) + g + 2 := by
  rw [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]; omega
