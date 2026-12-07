-- Prove2me | solution 1 for TuzaStrongInduction.thm24_self_contraction_iff_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:38:53.7133+00:00
-- url     : https://prove2.me/submissions/f5e19f05-2d2f-4fbd-a38f-c59bbd75a1e4

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (p q : Int) :
    36 * (105 * q - 11 * p) * q - 16 * (85 * q - 9 * p) * p
    = 4 * (36 * p * p - 439 * p * q + 945 * q * q) := by
  have h1 : 36 * (105 * q - 11 * p) * q = 3780 * (q * q) - 396 * (p * q) := by
    rw [Int.mul_sub, Int.sub_mul]
    have e1 : 36 * (105 * q) * q = 3780 * (q * q) := by
      calc 36 * (105 * q) * q = (36 * 105) * q * q := by rw [← Int.mul_assoc 36 105 q]
        _ = 3780 * (q * q) := by rw [Int.mul_assoc]; rfl
    have e2 : 36 * (11 * p) * q = 396 * (p * q) := by
      calc 36 * (11 * p) * q = (36 * 11) * p * q := by rw [← Int.mul_assoc 36 11 p]
        _ = 396 * (p * q) := by rw [Int.mul_assoc]; rfl
    omega
  have h2 : 16 * (85 * q - 9 * p) * p = 1360 * (p * q) - 144 * (p * p) := by
    rw [Int.mul_sub, Int.sub_mul]
    have e1 : 16 * (85 * q) * p = 1360 * (p * q) := by
      calc 16 * (85 * q) * p = (16 * 85) * q * p := by rw [← Int.mul_assoc 16 85 q]
        _ = 1360 * (q * p) := by rw [Int.mul_assoc]; rfl
        _ = 1360 * (p * q) := by rw [Int.mul_comm q p]
    have e2 : 16 * (9 * p) * p = 144 * (p * p) := by
      calc 16 * (9 * p) * p = (16 * 9) * p * p := by rw [← Int.mul_assoc 16 9 p]
        _ = 144 * (p * p) := by rw [Int.mul_assoc]; rfl
    omega
  have h3 : 4 * (36 * p * p - 439 * p * q + 945 * q * q)
            = 144 * (p * p) - 1756 * (p * q) + 3780 * (q * q) := by
    rw [Int.mul_add, Int.mul_sub]
    have a1 : 4 * (36 * p * p) = 144 * (p * p) := by
      calc 4 * (36 * p * p) = 4 * (36 * (p * p)) := by rw [Int.mul_assoc 36 p p]
        _ = (4 * 36) * (p * p) := (Int.mul_assoc 4 36 (p * p)).symm
        _ = 144 * (p * p) := rfl
    have a2 : 4 * (439 * p * q) = 1756 * (p * q) := by
      calc 4 * (439 * p * q) = 4 * (439 * (p * q)) := by rw [Int.mul_assoc 439 p q]
        _ = (4 * 439) * (p * q) := (Int.mul_assoc 4 439 (p * q)).symm
        _ = 1756 * (p * q) := rfl
    have a3 : 4 * (945 * q * q) = 3780 * (q * q) := by
      calc 4 * (945 * q * q) = 4 * (945 * (q * q)) := by rw [Int.mul_assoc 945 q q]
        _ = (4 * 945) * (q * q) := (Int.mul_assoc 4 945 (q * q)).symm
        _ = 3780 * (q * q) := rfl
    omega
  omega
