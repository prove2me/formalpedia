-- Prove2me | solution 2 for ModPHammingCapacity.zwNorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:54:11.72938+00:00
-- url     : https://prove2.me/submissions/ddcf47d6-a0ad-4c96-b529-17e28fae51bc

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution (u v : Int × Int) :
    zwNorm (zwMul u v) = zwNorm u * zwNorm v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  simp only [zwNorm, zwMul]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
  have e1 : a * c * (a * c) = a * a * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
  have e2 : b * d * (b * d) = b * b * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
  have e3 : a * d * (a * d) = a * a * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
  have e4 : b * c * (b * c) = b * b * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
  have e5 : a * c * (b * d) = a * b * (c * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc]
  have e6 : b * d * (a * c) = a * b * (c * d) := by
    rw [Int.mul_comm (b * d) (a * c), e5]
  have e7 : a * c * (a * d) = a * a * (c * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm c a d, ← Int.mul_assoc]
  have e8 : a * c * (b * c) = a * b * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
  have e9 : b * d * (a * d) = a * b * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc, Int.mul_comm b a]
  have e10 : b * d * (b * c) = b * b * (c * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
  have e11 : a * d * (b * c) = a * b * (c * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d b c, ← Int.mul_assoc, Int.mul_comm d c]
  have e12 : b * c * (a * d) = a * b * (c * d) := by
    rw [Int.mul_comm (b * c) (a * d), e11]
  have e13 : a * d * (b * d) = a * b * (d * d) := by
    rw [Int.mul_comm (a * d) (b * d), e9]
  have e14 : b * c * (b * d) = b * b * (c * d) := by
    rw [Int.mul_comm (b * c) (b * d), e10]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  omega
