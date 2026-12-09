-- Prove2me | solution 1 for PolyReconfigCore.legendre_k2_cancel_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:30:20.56998+00:00
-- url     : https://prove2.me/submissions/741937ac-f51e-425e-88cc-67d032e7cf45

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem solution (r s x : Int) :
    ((1 - r * r) + r * (r - s) = 1 - r * s) ∧
    (3 * ((-x) * (-x)) - 1 = 3 * (x * x) - 1) ∧
    (5 * ((-x) * (-x) * (-x)) - 3 * (-x) = -(5 * (x * x * x) - 3 * x)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_sub]; omega
  · rw [Int.neg_mul_neg]
  · rw [Int.neg_mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
