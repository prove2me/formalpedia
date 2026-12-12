-- Prove2me | solution 1 for QuantumKineticProofreading.int_sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:34:22.052212+00:00
-- url     : https://prove2.me/submissions/af1d1739-c98f-4325-b61e-1655a2b16cd1

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  if h : 0 < x then
    exact Int.mul_pos h h
  else
    have hn : 0 < -x := by omega
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_pos hn hn
