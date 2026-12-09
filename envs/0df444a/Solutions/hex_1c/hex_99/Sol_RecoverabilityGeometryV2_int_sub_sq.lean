-- Prove2me | solution 1 for RecoverabilityGeometryV2.int_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:47:14.812738+00:00
-- url     : https://prove2.me/submissions/d5c11476-700f-4478-a585-77a0dee00b78

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega
