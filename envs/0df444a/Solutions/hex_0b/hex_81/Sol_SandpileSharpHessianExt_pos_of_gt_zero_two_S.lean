-- Prove2me | solution 1 for SandpileSharpHessianExt.pos_of_gt_zero_two_S
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:17:06.461043+00:00
-- url     : https://prove2.me/submissions/29052da6-6d47-47ca-876d-485028f4d882

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {S m : Int} (hS : 1 ≤ S) (hm : 0 < 2 * S * m) : 1 ≤ m := by
  by_cases hle : m ≤ 0
  · have hmul : 2 * S * m ≤ 2 * S * 0 := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega
  · omega
