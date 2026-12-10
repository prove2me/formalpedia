-- Prove2me | solution 2 for Immanant3CycleRG.total_factor_deviation_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:03:00.01941+00:00
-- url     : https://prove2.me/submissions/2261e290-a741-4290-9770-659cc1204aa8

import Mathlib.Tactic
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (w S : Int) (hw : 1 ≤ w) (hS : 16 * w * w ≤ S) :
    24 * w * w + 2 * w * (w - 1) * S + 4 * w * w ≤ 4 * w * w * S ∧
    2 * (4 * w * w) ≤ S := by
  have hw2 : 1 ≤ w * w := by nlinarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hS), mul_nonneg (mul_nonneg (by linarith : (0:Int) ≤ w) (sub_nonneg.2 hw)) (sub_nonneg.2 hS), mul_nonneg (by linarith : (0:Int) ≤ w) (sub_nonneg.2 hw)]
  · nlinarith
