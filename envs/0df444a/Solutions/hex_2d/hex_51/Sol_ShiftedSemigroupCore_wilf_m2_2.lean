-- Prove2me | solution 2 for ShiftedSemigroupCore.wilf_m2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:06:10.201967+00:00
-- url     : https://prove2.me/submissions/8102e7c5-1a81-45c5-9edb-b0e03308340c

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    3 * d ^ 4 ≤ 4 * (3 * (d - 1) * d ^ 2 + (d - 1) ^ 4) := by
  have hdt : d = (d - 3) + 3 := by omega
  generalize ht : d - 3 = t at hdt
  subst hdt
  have h3_2 : (t + 3) ^ 2 = t * t + 6 * t + 9 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h3_4 : (t + 3) ^ 4 = (t + 3) ^ 2 * (t + 3) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h2_2 : (t + 2) ^ 2 = t * t + 4 * t + 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2_4 : (t + 2) ^ 4 = (t + 2) ^ 2 * (t + 2) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hd1 : t + 3 - 1 = t + 2 := by omega
  rw [hd1, h3_4, h2_4, h3_2, h2_2]
  have he1 : (t * t + 6 * t + 9) * (t * t + 6 * t + 9) =
      t * t * (t * t) + 12 * (t * t * t) + 54 * (t * t) + 108 * t + 81 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have a1 : t * t * (6 * t) = 6 * (t * t * t) := by
      calc t * t * (6 * t) = 6 * t * (t * t) := Nat.mul_comm _ _
        _ = 6 * (t * (t * t)) := Nat.mul_assoc _ _ _
        _ = 6 * (t * t * t) := by rw [Nat.mul_assoc]
    have a2 : 6 * t * (t * t) = 6 * (t * t * t) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
    have a3 : 6 * t * (6 * t) = 36 * (t * t) := by
      calc 6 * t * (6 * t) = 6 * (t * (6 * t)) := Nat.mul_assoc _ _ _
        _ = 6 * (6 * (t * t)) := by rw [Nat.mul_left_comm t 6 t]
        _ = (6 * 6) * (t * t) := (Nat.mul_assoc 6 6 (t * t)).symm
    have a4 : t * t * 9 = 9 * (t * t) := Nat.mul_comm _ _
    omega
  have he2 : (t * t + 4 * t + 4) * (t * t + 4 * t + 4) =
      t * t * (t * t) + 8 * (t * t * t) + 24 * (t * t) + 32 * t + 16 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have a1 : t * t * (4 * t) = 4 * (t * t * t) := by
      calc t * t * (4 * t) = 4 * t * (t * t) := Nat.mul_comm _ _
        _ = 4 * (t * (t * t)) := Nat.mul_assoc _ _ _
        _ = 4 * (t * t * t) := by rw [Nat.mul_assoc]
    have a2 : 4 * t * (t * t) = 4 * (t * t * t) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
    have a3 : 4 * t * (4 * t) = 16 * (t * t) := by
      calc 4 * t * (4 * t) = 4 * (t * (4 * t)) := Nat.mul_assoc _ _ _
        _ = 4 * (4 * (t * t)) := by rw [Nat.mul_left_comm t 4 t]
        _ = (4 * 4) * (t * t) := (Nat.mul_assoc 4 4 (t * t)).symm
    have a4 : t * t * 4 = 4 * (t * t) := Nat.mul_comm _ _
    omega
  have he3 : 3 * (t + 2) * (t * t + 6 * t + 9) =
      3 * (t * t * t) + 24 * (t * t) + 63 * t + 54 := by
    have hpre : 3 * (t + 2) = 3 * t + 6 := by rw [Nat.mul_add]
    rw [hpre, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have a1 : 3 * t * (t * t) = 3 * (t * t * t) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
    have a2 : 3 * t * (6 * t) = 18 * (t * t) := by
      calc 3 * t * (6 * t) = 3 * (t * (6 * t)) := Nat.mul_assoc _ _ _
        _ = 3 * (6 * (t * t)) := by rw [Nat.mul_left_comm t 6 t]
        _ = (3 * 6) * (t * t) := (Nat.mul_assoc 3 6 (t * t)).symm
    omega
  rw [he1, he2, he3]
  omega
