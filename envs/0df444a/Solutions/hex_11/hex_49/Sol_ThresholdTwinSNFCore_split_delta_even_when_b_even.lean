-- Prove2me | solution 1 for ThresholdTwinSNFCore.split_delta_even_when_b_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:42:23.915006+00:00
-- url     : https://prove2.me/submissions/17824328-4a16-4caa-9d45-37adfb578b7f

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (a k : Int) :
    (a * (2 * k) - 2 * a - 2 * (2 * k) + 2) % 2 = 0 := by
  have h : a * (2 * k) = 2 * (a * k) := by
    rw [Int.mul_left_comm]
  rw [h]
  omega
