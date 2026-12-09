-- Prove2me | solution 1 for SignedHermitianBN.c5_extremal_quintic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:34:16.172139+00:00
-- url     : https://prove2.me/submissions/1cd23dd5-01ed-4891-88e9-3542c149e337

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (x : Int) :
    (x + 2) * ((x * x - x - 1) * (x * x - x - 1)) =
      x * x * x * x * x - 5 * (x * x * x) + 5 * x + 2 := by
  have hsq : (x * x - x - 1) * (x * x - x - 1) =
      x * x * x * x - 2 * (x * x * x) - x * x + 2 * x + 1 := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have c1 : x * x * (x * x) = x * x * x * x := by rw [← Int.mul_assoc (x * x) x x]
    have c2 : x * x * x = x * (x * x) := Int.mul_assoc x x x
    have c3 : 2 * (x * x * x) = x * x * x + x * x * x := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, Int.add_mul, Int.one_mul]
    rw [c1, ← c2, c3]
    omega
  rw [hsq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub,
      Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_one]
  have e1 : x * (x * x * x * x) = x * x * x * x * x := by
    rw [← Int.mul_assoc x (x * x * x) x, ← Int.mul_assoc x (x * x) x, ← Int.mul_assoc x x x]
  have e2 : x * (2 * (x * x * x)) = 2 * (x * x * x * x) := by
    rw [Int.mul_left_comm x 2 (x * x * x), ← Int.mul_assoc x (x * x) x, ← Int.mul_assoc x x x]
  have e3 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have e4 : x * (2 * x) = 2 * (x * x) := Int.mul_left_comm x 2 x
  have e5 : 2 * (2 * (x * x * x)) = 4 * (x * x * x) := by rw [← Int.mul_assoc 2 2 (x * x * x)]; rfl
  have e6 : 2 * (2 * x) = 4 * x := by rw [← Int.mul_assoc 2 2 x]; rfl
  rw [e1, e2, e3, e4, e5, e6]
  omega
