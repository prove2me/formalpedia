-- Prove2me | solution 1 for TuzaStrongInduction.thm31_quadratic_completing_the_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:44:20.52248+00:00
-- url     : https://prove2.me/submissions/74b1839e-8ccf-4dcc-b625-97a1383f88d5

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (p q : Int) :
    144 * (36 * p * p - 439 * p * q + 945 * q * q)
    = (72 * p - 439 * q) * (72 * p - 439 * q) - D * q * q := by
  have hL : 144 * (36 * p * p - 439 * p * q + 945 * q * q)
            = 5184 * (p * p) - 63216 * (p * q) + 136080 * (q * q) := by
    rw [Int.mul_add, Int.mul_sub]
    have a1 : 144 * (36 * p * p) = 5184 * (p * p) := by
      calc 144 * (36 * p * p) = 144 * (36 * (p * p)) := by rw [Int.mul_assoc 36 p p]
        _ = (144 * 36) * (p * p) := (Int.mul_assoc 144 36 (p * p)).symm
        _ = 5184 * (p * p) := rfl
    have a2 : 144 * (439 * p * q) = 63216 * (p * q) := by
      calc 144 * (439 * p * q) = 144 * (439 * (p * q)) := by rw [Int.mul_assoc 439 p q]
        _ = (144 * 439) * (p * q) := (Int.mul_assoc 144 439 (p * q)).symm
        _ = 63216 * (p * q) := rfl
    have a3 : 144 * (945 * q * q) = 136080 * (q * q) := by
      calc 144 * (945 * q * q) = 144 * (945 * (q * q)) := by rw [Int.mul_assoc 945 q q]
        _ = (144 * 945) * (q * q) := (Int.mul_assoc 144 945 (q * q)).symm
        _ = 136080 * (q * q) := rfl
    omega
  have hR : (72 * p - 439 * q) * (72 * p - 439 * q) - D * q * q
            = 5184 * (p * p) - 63216 * (p * q) + (192721 - D) * (q * q) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have c1 : 72 * (p * (72 * p)) = 5184 * (p * p) := by
      calc 72 * (p * (72 * p)) = 72 * (72 * (p * p)) := by
            rw [← Int.mul_assoc p 72 p, Int.mul_comm p 72, Int.mul_assoc]
        _ = 5184 * (p * p) := by rw [← Int.mul_assoc]; rfl
    have c2 : 72 * (p * (439 * q)) = 31608 * (p * q) := by
      calc 72 * (p * (439 * q)) = 72 * (439 * (p * q)) := by
            rw [← Int.mul_assoc p 439 q, Int.mul_comm p 439, Int.mul_assoc]
        _ = 31608 * (p * q) := by rw [← Int.mul_assoc]; rfl
    have c3 : 439 * (q * (72 * p)) = 31608 * (p * q) := by
      calc 439 * (q * (72 * p)) = 439 * (72 * (q * p)) := by
            rw [← Int.mul_assoc q 72 p, Int.mul_comm q 72, Int.mul_assoc]
        _ = 31608 * (p * q) := by rw [← Int.mul_assoc, Int.mul_comm q p]; rfl
    have c4 : 439 * (q * (439 * q)) = 192721 * (q * q) := by
      calc 439 * (q * (439 * q)) = 439 * (439 * (q * q)) := by
            rw [← Int.mul_assoc q 439 q, Int.mul_comm q 439, Int.mul_assoc]
        _ = 192721 * (q * q) := by rw [← Int.mul_assoc]; rfl
    have c5 : (192721 - D) * (q * q) = 192721 * (q * q) - D * (q * q) := Int.sub_mul _ _ _
    omega
  have hD : 192721 - D = 136080 := by decide
  rw [hL, hR, hD]
