-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t02_signless_phi5_const4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:01:20.386263+00:00
-- url     : https://prove2.me/submissions/6a48c2e9-e662-4b1d-9ea4-1ec7d3d675c8

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution (x : Int) :
    (x + 1)^2 * (x^4 + x^3 + x^2 + x + 1) + 4 * x^3
      = x^6 + 3 * x^5 + 4 * x^4 + 8 * x^3 + 4 * x^2 + 3 * x + 1 := by
  simp [Int.mul_add, Int.add_mul, Int.pow_succ, Int.mul_assoc]
  omega
