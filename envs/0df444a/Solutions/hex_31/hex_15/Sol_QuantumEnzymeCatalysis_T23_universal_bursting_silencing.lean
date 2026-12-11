-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T23_universal_bursting_silencing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:05:06.325567+00:00
-- url     : https://prove2.me/submissions/0f194038-428b-458a-b0b4-08525dd4bed2

import Theorems.hex_03.hex_9e.Thm_QuantumEnzymeCatalysis_mul_sq_nonneg
import Theorems.hex_fe.hex_97.Thm_QuantumEnzymeCatalysis_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (s k A d y : Int)
    (hs : 0 < s) (hk : 0 ≤ k) (hA : 2 ≤ A) (hy : 0 < y) :
    0 < (s + k) * (A * A * (A + 2) + (A - 2) * (d * d)) + A * (A * A + A * y + d * d) := by
  have p1 : 0 < A * A * (A + 2) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have p2 : 0 ≤ (A - 2) * (d * d) := mul_sq_nonneg (A - 2) d (by omega)
  have p3 : 0 < (s + k) * (A * A * (A + 2) + (A - 2) * (d * d)) := Int.mul_pos (by omega) (by omega)
  have p4 : 0 ≤ d * d := sq_nonneg d
  have p5 : 0 < A * y := Int.mul_pos (by omega) hy
  have p6 : 0 < A * A := Int.mul_pos (by omega) (by omega)
  have p7 : 0 < A * (A * A + A * y + d * d) := Int.mul_pos (by omega) (by omega)
  omega
