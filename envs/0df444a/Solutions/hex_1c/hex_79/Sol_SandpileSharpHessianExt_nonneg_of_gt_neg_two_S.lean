-- Prove2me | solution 1 for SandpileSharpHessianExt.nonneg_of_gt_neg_two_S
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:16:49.756884+00:00
-- url     : https://prove2.me/submissions/d74e6f72-2d69-46b7-93c7-6d035238ed56

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {S m : Int} (hS : 1 ≤ S) (hm : -2 * S < 2 * S * m) : 0 ≤ m := by
  by_cases hneg : m ≤ -1
  · have hmul : 2 * S * m ≤ 2 * S * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
    omega
  · omega
