-- Prove2me | solution 2 for OV96.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:14:20.40619+00:00
-- url     : https://prove2.me/submissions/9302245a-c0d8-43ee-990a-66e9ea5e3aa7

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]; exact Int.mul_nonneg h' h'
