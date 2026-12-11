-- Prove2me | solution 1 for YM246.su3_cubic_strictly_monotone_and_bracketed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:41:43.400571+00:00
-- url     : https://prove2.me/submissions/cc38211c-16a5-4947-859d-8bf9d307c83c

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP
import Theorems.hex_ab.hex_04.Thm_YM246_int_sq_nonneg

open YM246

theorem solution (p q : Int) (hq : q ≠ 0) :
    60 * (60 * p * p - 136 * p * q + 109 * q * q) =
      (60 * p - 68 * q) * (60 * p - 68 * q) + 1916 * (q * q) ∧
    (60 * p - 68 * q) * (60 * p - 68 * q) + 1916 * (q * q) > 0 ∧
    ((20 : Int) * 224 * 224 * 224 - 68 * 224 * 224 * 100 + 109 * 224 * 100 * 100 - 128 * 100 * 100 * 100 < 0) ∧
    ((20 : Int) * 225 * 225 * 225 - 68 * 225 * 225 * 100 + 109 * 225 * 100 * 100 - 128 * 100 * 100 * 100 > 0) := by
  have hq2 : q * q > 0 := by
    have hnn := int_sq_nonneg q
    have hne : q * q ≠ 0 := Int.mul_ne_zero hq hq
    omega
  have hid : 60 * (60 * p * p - 136 * p * q + 109 * q * q) =
      (60 * p - 68 * q) * (60 * p - 68 * q) + 1916 * (q * q) := by
    let u := 60 * p
    let v := 68 * q
    have hexp : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
      omega
    have hu2 : u * u = 3600 * (p * p) := by
      change (60 * p) * (60 * p) = 3600 * (p * p)
      have ht : (60 * p) * (60 * p) = (60 * 60) * (p * p) := by
        calc (60 * p) * (60 * p)
            = 60 * (p * (60 * p)) := Int.mul_assoc 60 p (60 * p)
          _ = 60 * (60 * (p * p)) := by rw [Int.mul_left_comm p 60 p]
          _ = (60 * 60) * (p * p) := by rw [Int.mul_assoc]
      rw [ht]; rfl
    have hv2 : v * v = 4624 * (q * q) := by
      change (68 * q) * (68 * q) = 4624 * (q * q)
      have ht : (68 * q) * (68 * q) = (68 * 68) * (q * q) := by
        calc (68 * q) * (68 * q)
            = 68 * (q * (68 * q)) := Int.mul_assoc 68 q (68 * q)
          _ = 68 * (68 * (q * q)) := by rw [Int.mul_left_comm q 68 q]
          _ = (68 * 68) * (q * q) := by rw [Int.mul_assoc]
      rw [ht]; rfl
    have huv : 2 * (u * v) = 8160 * (p * q) := by
      change 2 * ((60 * p) * (68 * q)) = 8160 * (p * q)
      have ht : 2 * ((60 * p) * (68 * q)) = (2 * (60 * 68)) * (p * q) := by
        calc 2 * ((60 * p) * (68 * q))
            = 2 * (60 * (p * (68 * q))) := by simp only [Int.mul_assoc]
          _ = 2 * (60 * (68 * (p * q))) := by rw [Int.mul_left_comm p 68 q]
          _ = (2 * (60 * 68)) * (p * q) := by simp only [Int.mul_assoc]
      rw [ht]; rfl
    have hlhs : 60 * (60 * p * p - 136 * p * q + 109 * q * q) =
        3600 * (p * p) - 8160 * (p * q) + 6540 * (q * q) := by
      rw [Int.mul_add, Int.mul_sub]
      have t1 : 60 * (60 * p * p) = 3600 * (p * p) := by
        have ht : 60 * (60 * p * p) = (60 * 60) * (p * p) := by simp only [Int.mul_assoc]
        rw [ht]; rfl
      have t2 : 60 * (136 * p * q) = 8160 * (p * q) := by
        have ht : 60 * (136 * p * q) = (60 * 136) * (p * q) := by simp only [Int.mul_assoc]
        rw [ht]; rfl
      have t3 : 60 * (109 * q * q) = 6540 * (q * q) := by
        have ht : 60 * (109 * q * q) = (60 * 109) * (q * q) := by simp only [Int.mul_assoc]
        rw [ht]; rfl
      rw [t1, t2, t3]
    change 60 * (60 * p * p - 136 * p * q + 109 * q * q) = (u - v) * (u - v) + 1916 * (q * q)
    omega
  refine ⟨hid, ?_, by decide, by decide⟩
  have h1 := int_sq_nonneg (60 * p - 68 * q)
  omega
