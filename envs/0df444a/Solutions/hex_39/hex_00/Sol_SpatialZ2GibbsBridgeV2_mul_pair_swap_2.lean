-- Prove2me | solution 2 for SpatialZ2GibbsBridgeV2.mul_pair_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:54:50.408754+00:00
-- url     : https://prove2.me/submissions/0ff6e46d-d99d-4e26-a3a3-19495fc1817a

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc
    (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * ((c * d) * b) := by rw [Int.mul_comm b (c * d)]
    _ = a * (c * (d * b)) := by rw [Int.mul_assoc c d b]
    _ = a * (c * (b * d)) := by rw [Int.mul_comm d b]
    _ = (a * c) * (b * d) := (Int.mul_assoc a c (b * d)).symm
