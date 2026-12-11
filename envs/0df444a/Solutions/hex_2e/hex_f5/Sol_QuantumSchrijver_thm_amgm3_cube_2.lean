-- Prove2me | solution 2 for QuantumSchrijver.thm_amgm3_cube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:48:50.370669+00:00
-- url     : https://prove2.me/submissions/73ec0334-e56e-4260-a24b-6ea8da51c077

import Theorems.hex_52.hex_a9.Thm_QuantumSchrijver_sq_nonneg

open QuantumSchrijver

theorem solution (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * (y * z)) ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have hid : 2 * ((x + y + z) * (x + y + z) * (x + y + z) - 27 * (x * (y * z))) =
      (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) +
      6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) := by
    have c1 : y * x = x * y := Int.mul_comm y x
    have c2 : z * x = x * z := Int.mul_comm z x
    have c3 : z * y = y * z := Int.mul_comm z y
    have h1 : y * (x * x) = x * (x * y) := by rw [Int.mul_comm y (x * x), Int.mul_assoc]
    have h2 : y * (x * y) = x * (y * y) := by rw [Int.mul_comm y (x * y), Int.mul_assoc]
    have h3 : y * (x * z) = x * (y * z) := by rw [Int.mul_comm y (x * z), Int.mul_assoc, c3]
    have h4 : z * (x * x) = x * (x * z) := by rw [Int.mul_comm z (x * x), Int.mul_assoc]
    have h5 : z * (x * y) = x * (y * z) := by rw [Int.mul_comm z (x * y), Int.mul_assoc]
    have h6 : z * (x * z) = x * (z * z) := by rw [Int.mul_comm z (x * z), Int.mul_assoc]
    have h7 : z * (y * y) = y * (y * z) := by rw [Int.mul_comm z (y * y), Int.mul_assoc]
    have h8 : z * (y * z) = y * (z * z) := by rw [Int.mul_comm z (y * z), Int.mul_assoc]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc,
               c1, c2, c3, h1, h2, h3, h4, h5, h6, h7, h8]
    omega
  have hp1 : 0 ≤ (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) :=
    Int.mul_nonneg (by omega) (by
      have := sq_nonneg (x - y)
      have := sq_nonneg (y - z)
      have := sq_nonneg (z - x)
      omega)
  have hp2 : 0 ≤ x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y)) := by
    have a1 := Int.mul_nonneg hx (sq_nonneg (y - z))
    have a2 := Int.mul_nonneg hy (sq_nonneg (z - x))
    have a3 := Int.mul_nonneg hz (sq_nonneg (x - y))
    omega
  omega
