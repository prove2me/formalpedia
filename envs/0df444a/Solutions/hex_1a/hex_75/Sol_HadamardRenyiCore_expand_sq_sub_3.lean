-- Prove2me | solution 3 for HadamardRenyiCore.expand_sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:49:31.798914+00:00
-- url     : https://prove2.me/submissions/c02dd105-7d8d-4904-8986-6e974641628e

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega
