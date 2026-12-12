-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:54:28.783257+00:00
-- url     : https://prove2.me/submissions/e67c3c24-1f5b-4749-bfa1-3423d605d8cf

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have heq : a * a = (-a) * (-a) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'
