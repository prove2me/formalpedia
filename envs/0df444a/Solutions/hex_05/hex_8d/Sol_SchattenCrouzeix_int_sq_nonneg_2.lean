-- Prove2me | solution 2 for SchattenCrouzeix.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:45:04.234517+00:00
-- url     : https://prove2.me/submissions/7e0a3cb4-4b9c-4d85-92b4-613c6c068569

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    simpa [Int.neg_mul_neg] using h
