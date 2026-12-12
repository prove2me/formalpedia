-- Prove2me | solution 1 for BraidLogConcavityCore.corner_strict_lc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:04:43.056863+00:00
-- url     : https://prove2.me/submissions/1a0b8edc-4eb2-450c-abe7-9cd5ee13dfce

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (P ap : Int) (hP : 1 ≤ P) (hap : ap ≤ P) :
    (P - 1) * ap < P ^ 2 := by
  have h : P ^ 2 = P * P := by simp [Int.pow_succ]
  rw [h]
  have h1 : (P - 1) * ap ≤ (P - 1) * P := Int.mul_le_mul_of_nonneg_left hap (by omega)
  have h2 : (P - 1) * P = P * P - P := by rw [Int.sub_mul, Int.one_mul]
  omega
