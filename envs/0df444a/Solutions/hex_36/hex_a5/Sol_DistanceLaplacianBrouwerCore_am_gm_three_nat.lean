-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.am_gm_three_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:01:55.808066+00:00
-- url     : https://prove2.me/submissions/105a3fd3-5565-4a2c-8795-56ba1a698439

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD
import Theorems.hex_30.hex_4f.Thm_DistanceLaplacianBrouwerCore_am_gm_three_sorted

open DistanceLaplacianBrouwerCore

theorem solution (x y z : Nat) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hxy
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hyz
      exact am_gm_three_sorted x b c
    · have hzy : z ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge hyz)
      by_cases hxz : x ≤ z
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hxz
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hzy
        have h := am_gm_three_sorted x b c
        have hl : 27 * x * (x + b + c) * (x + b) = 27 * x * (x + b) * (x + b + c) := by
          simp only [Nat.mul_assoc]; rw [Nat.mul_comm (x + b + c) (x + b)]
        have hr : x + (x + b + c) + (x + b) = x + (x + b) + (x + b + c) := by omega
        rw [hl, hr]; exact h
      · have hzx : z ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge hxz)
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hzx
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hxy
        have h := am_gm_three_sorted z b c
        have hl : 27 * (z + b) * (z + b + c) * z = 27 * z * (z + b) * (z + b + c) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_comm (z + b + c) z, Nat.mul_left_comm (z + b) z]
        have hr : (z + b) + (z + b + c) + z = z + (z + b) + (z + b + c) := by omega
        rw [hl, hr]; exact h
  · have hyx : y ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge hxy)
    by_cases hxz : x ≤ z
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hyx
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hxz
      have h := am_gm_three_sorted y b c
      have hl : 27 * (y + b) * y * (y + b + c) = 27 * y * (y + b) * (y + b + c) := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (y + b) y]
      have hr : (y + b) + y + (y + b + c) = y + (y + b) + (y + b + c) := by omega
      rw [hl, hr]; exact h
    · have hzx : z ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge hxz)
      by_cases hyz : y ≤ z
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hyz
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hzx
        have h := am_gm_three_sorted y b c
        have hl : 27 * (y + b + c) * y * (y + b) = 27 * y * (y + b) * (y + b + c) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_left_comm (y + b + c) y, Nat.mul_comm (y + b + c) (y + b)]
        have hr : (y + b + c) + y + (y + b) = y + (y + b) + (y + b + c) := by omega
        rw [hl, hr]; exact h
      · have hzy : z ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge hyz)
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hzy
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hyx
        have h := am_gm_three_sorted z b c
        have hl : 27 * (z + b + c) * (z + b) * z = 27 * z * (z + b) * (z + b + c) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_comm (z + b) z, Nat.mul_left_comm (z + b + c) z, Nat.mul_comm (z + b + c) (z + b)]
        have hr : (z + b + c) + (z + b) + z = z + (z + b) + (z + b + c) := by omega
        rw [hl, hr]; exact h
