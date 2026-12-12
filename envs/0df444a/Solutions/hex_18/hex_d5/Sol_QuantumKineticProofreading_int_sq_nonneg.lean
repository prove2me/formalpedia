-- Prove2me | solution 1 for QuantumKineticProofreading.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:34:05.627731+00:00
-- url     : https://prove2.me/submissions/8253b1e3-a98d-4765-895f-6b3c136b260c

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hn hn
