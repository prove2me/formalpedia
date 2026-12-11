-- Prove2me | solution 1 for ReinhartNDL.sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:37:33.288117+00:00
-- url     : https://prove2.me/submissions/62059c08-d8c0-4497-aa39-52310f93bd93

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega
