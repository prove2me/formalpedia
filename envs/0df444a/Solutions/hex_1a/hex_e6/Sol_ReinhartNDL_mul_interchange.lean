-- Prove2me | solution 1 for ReinhartNDL.mul_interchange
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:38:01.240036+00:00
-- url     : https://prove2.me/submissions/ec1e63c5-4f82-452b-8662-e81f11ddb047

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (a u b v : Int) :
    (a * u) * (b * v) = (a * b) * (u * v) := by
  calc (a * u) * (b * v) = a * (u * (b * v)) := Int.mul_assoc a u (b * v)
    _ = a * ((u * b) * v) := by rw [Int.mul_assoc u b v]
    _ = a * ((b * u) * v) := by rw [Int.mul_comm u b]
    _ = a * (b * (u * v)) := by rw [Int.mul_assoc b u v]
    _ = (a * b) * (u * v) := (Int.mul_assoc a b (u * v)).symm
