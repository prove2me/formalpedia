-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t04_schur_signless_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:01:53.951772+00:00
-- url     : https://prove2.me/submissions/3dbcaadb-de27-4c97-8f52-73f9c5a8c432

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution (x : Int) :
    (x^2 + 3 * x + 1) * (x^4 + 3 * x^2 + 1) - x^3
      = x^6 + 3 * x^5 + 4 * x^4 + 8 * x^3 + 4 * x^2 + 3 * x + 1 := by
  have h3x : (3 : Int) * x = x + x + x := by omega
  have h3x2 : (3 : Int) * x^2 = x^2 + x^2 + x^2 := by omega
  have h3x5 : (3 : Int) * x^5 = x^5 + x^5 + x^5 := by omega
  have h4x4 : (4 : Int) * x^4 = x^4 + x^4 + x^4 + x^4 := by omega
  have h8x3 : (8 : Int) * x^3 = x^3 + x^3 + x^3 + x^3 + x^3 + x^3 + x^3 + x^3 := by omega
  have h4x2 : (4 : Int) * x^2 = x^2 + x^2 + x^2 + x^2 := by omega
  rw [h3x, h3x2, h3x5, h4x4, h8x3, h4x2]
  simp [Int.mul_add, Int.add_mul, Int.pow_succ, Int.mul_assoc]
  omega
