-- Prove2me | solution 1 for HadamardRenyiCore.mul_swap_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:35:37.388487+00:00
-- url     : https://prove2.me/submissions/d19eafdb-bed4-4ef1-a1cb-c0a6ee5c3bb4

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc _ _ _
    _ = a * (c * (b * d)) := by rw [Int.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Int.mul_assoc _ _ _).symm
