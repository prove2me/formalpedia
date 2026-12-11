-- Prove2me | solution 2 for CommutatorMagic.critical_knife_edge_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:41:16.654956+00:00
-- url     : https://prove2.me/submissions/6c7e94d7-94b9-4f88-9816-2b56c8596ce0

import Mathlib.Tactic

theorem solution :
    (3 : Int) * (15 + 1) * 25 = 16 * 5 * 15 ∧
    (16 : Int) * 225 = 9 * 25 * 16 ∧
    (4 : Int) * 4 * 9 * 25 - 16 * 225 = 0 := by norm_num
