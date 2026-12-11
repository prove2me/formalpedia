-- Prove2me | solution 1 for ReinhartNDL.mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:37:44.650381+00:00
-- url     : https://prove2.me/submissions/f1fa1317-ec10-4f1f-be3d-468e181a4f57

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (a b : Int) : (a * b) * (a * b) = (a * a) * (b * b) := by
  calc (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc a b (a * b)
    _ = a * ((b * a) * b) := by rw [Int.mul_assoc b a b]
    _ = a * ((a * b) * b) := by rw [Int.mul_comm b a]
    _ = a * (a * (b * b)) := by rw [Int.mul_assoc a b b]
    _ = (a * a) * (b * b) := (Int.mul_assoc a a (b * b)).symm
