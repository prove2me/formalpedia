-- Prove2me | solution 2 for SandpileSharpHessianExt.pos_of_gt_zero_two_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:17:16.927858+00:00
-- url     : https://prove2.me/submissions/81dff4c2-724f-4d39-84da-b519aaecb6be

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {S m : Int} (hS : 1 ≤ S) (hm : 0 < 2 * S * m) : 1 ≤ m := by
  apply Classical.byContradiction; intro h
  have h1 : m ≤ 0 := by omega
  have : 2 * S * m ≤ 2 * S * 0 := Int.mul_le_mul_of_nonneg_left h1 (by omega)
  omega
