-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:54:18.4117+00:00
-- url     : https://prove2.me/submissions/e8c68b37-a8f1-4e5c-b0d7-e701e33253f2

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    rw [heq] at hm
    exact hm
