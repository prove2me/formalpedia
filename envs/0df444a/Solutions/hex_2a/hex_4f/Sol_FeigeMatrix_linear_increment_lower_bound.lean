-- Prove2me | solution 1 for FeigeMatrix.linear_increment_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:27:10.608475+00:00
-- url     : https://prove2.me/submissions/3dc5ab1f-ae20-404b-8c32-58157bdcdd46

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (L a1 a2 w1 w2 w3 c : Int)
    (h0 : 0 <= a1) (h12 : a1 <= a2) (h2L : a2 <= L)
    (hw1 : c <= w1) (hw2 : c <= w2) (hw3 : c <= w3) :
    L * c <= a1 * w1 + (a2 - a1) * w2 + (L - a2) * w3 := by
  have p1 : a1 * c <= a1 * w1 := Int.mul_le_mul_of_nonneg_left hw1 h0
  have p2 : (a2 - a1) * c <= (a2 - a1) * w2 := Int.mul_le_mul_of_nonneg_left hw2 (by omega)
  have p3 : (L - a2) * c <= (L - a2) * w3 := Int.mul_le_mul_of_nonneg_left hw3 (by omega)
  have hsum : a1 * c + (a2 - a1) * c + (L - a2) * c = L * c := by
    rw [← Int.add_mul, ← Int.add_mul]
    have : a1 + (a2 - a1) + (L - a2) = L := by omega
    rw [this]
  omega
