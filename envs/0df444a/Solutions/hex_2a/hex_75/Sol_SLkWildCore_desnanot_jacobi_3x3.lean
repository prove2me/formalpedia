-- Prove2me | solution 1 for SLkWildCore.desnanot_jacobi_3x3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:18:42.723985+00:00
-- url     : https://prove2.me/submissions/5e9ee868-7163-4e3e-81de-edd4b70cf9b3

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (a b c d e f g h i : Int) :
    e * det3 a b c d e f g h i =
      det2 a b d e * det2 e f h i - det2 b c e f * det2 d e g h := by
  unfold det3 det2
  have h1 : e * (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) =
      a * e * e * i - a * e * f * h - b * d * e * i + b * e * f * g + c * d * e * h - c * e * e * g := by
    have s1 : e * (a * (e * i)) = a * e * e * i := by
      rw [Int.mul_left_comm e a, ← Int.mul_assoc, ← Int.mul_assoc]
    have s2 : e * (a * (f * h)) = a * e * f * h := by
      rw [Int.mul_left_comm e a, ← Int.mul_assoc, ← Int.mul_assoc]
    have s3 : e * (b * (d * i)) = b * d * e * i := by
      rw [Int.mul_left_comm e b, Int.mul_left_comm e d, ← Int.mul_assoc, ← Int.mul_assoc]
    have s4 : e * (b * (f * g)) = b * e * f * g := by
      rw [Int.mul_left_comm e b, ← Int.mul_assoc, ← Int.mul_assoc]
    have s5 : e * (c * (d * h)) = c * d * e * h := by
      rw [Int.mul_left_comm e c, Int.mul_left_comm e d, ← Int.mul_assoc, ← Int.mul_assoc]
    have s6 : e * (c * (e * g)) = c * e * e * g := by
      rw [Int.mul_left_comm e c, ← Int.mul_assoc, ← Int.mul_assoc]
    simp only [Int.mul_sub, Int.mul_add]
    rw [s1, s2, s3, s4, s5, s6]
    omega
  have h2 : (a * e - b * d) * (e * i - f * h) - (b * f - c * e) * (d * h - e * g) =
      a * e * e * i - a * e * f * h - b * d * e * i + b * e * f * g + c * d * e * h - c * e * e * g := by
    have hmul : (b * d) * (f * h) = (b * f) * (d * h) := by
      calc (b * d) * (f * h) = b * (d * (f * h)) := by rw [Int.mul_assoc]
        _ = b * (f * (d * h)) := by rw [Int.mul_left_comm d f h]
        _ = (b * f) * (d * h) := by rw [← Int.mul_assoc]
    have ht1 : (a * e) * (e * i) = a * e * e * i := by simp only [Int.mul_assoc]
    have ht2 : (a * e) * (f * h) = a * e * f * h := by simp only [Int.mul_assoc]
    have ht3 : (b * d) * (e * i) = b * d * e * i := by simp only [Int.mul_assoc]
    have ht4 : (b * f) * (e * g) = b * e * f * g := by
      calc (b * f) * (e * g) = b * (f * (e * g)) := by rw [Int.mul_assoc]
        _ = b * (e * (f * g)) := by rw [Int.mul_left_comm f e g]
        _ = b * e * f * g := by simp only [Int.mul_assoc]
    have ht5 : (c * e) * (d * h) = c * d * e * h := by
      calc (c * e) * (d * h) = c * (e * (d * h)) := by rw [Int.mul_assoc]
        _ = c * (d * (e * h)) := by rw [Int.mul_left_comm e d h]
        _ = c * d * e * h := by simp only [Int.mul_assoc]
    have ht6 : (c * e) * (e * g) = c * e * e * g := by simp only [Int.mul_assoc]
    simp only [Int.sub_mul, Int.mul_sub]
    rw [ht1, ht2, ht3, ht4, ht5, ht6, hmul]
    omega
  rw [h1, h2]
