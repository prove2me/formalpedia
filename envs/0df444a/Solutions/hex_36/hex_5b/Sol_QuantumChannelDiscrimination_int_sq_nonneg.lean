-- Prove2me | solution 1 for QuantumChannelDiscrimination.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:06:01.194562+00:00
-- url     : https://prove2.me/submissions/8e968950-9d3e-4fbd-ba90-5804b8112e82

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hmul]
    exact Int.mul_nonneg h' h'
