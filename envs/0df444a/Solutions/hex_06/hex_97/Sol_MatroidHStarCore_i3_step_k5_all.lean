-- Prove2me | solution 1 for MatroidHStarCore.i3_step_k5_all
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:41:23.727655+00:00
-- url     : https://prove2.me/submissions/17a4344c-622b-4d6f-9242-54a493f07e70

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (hn : 412 ≤ n) :
    2 * (n + 1) ^ 2 < 3 * n ^ 2 ∧
    (n + 1) ^ 2 < 2 * (n - 3) ^ 2 ∧
    (n + 1) * (n - 5) * ((n + 1) * (n - 5)) < 2 * ((n - 3) * (n - 9) * ((n - 3) * (n - 9))) := by
  have h1 : (n + 1) ^ 2 = (n + 1) * (n + 1) := by simp [Nat.pow_succ]
  have h2 : n ^ 2 = n * n := by simp [Nat.pow_succ]
  have h3 : (n - 3) ^ 2 = (n - 3) * (n - 3) := by simp [Nat.pow_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2]
    have hm : 412 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have he : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [he]; omega
  · rw [h1, h3]
    have hge : 409 ≤ n - 3 := by omega
    have hm : 409 * (n - 3) ≤ (n - 3) * (n - 3) := Nat.mul_le_mul_right (n - 3) hge
    have he : (n + 1) * (n + 1) = (n - 3) * (n - 3) + 8 * (n - 3) + 16 := by
      have : n + 1 = (n - 3) + 4 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [he]; omega
  · have hlin : 5 * ((n + 1) * (n - 5)) < 7 * ((n - 3) * (n - 9)) := by
      let m := n - 9
      have hm : 403 ≤ m := by omega
      have hsq : 403 * m ≤ m * m := Nat.mul_le_mul_right m hm
      have hL : (n + 1) * (n - 5) = m * m + 14 * m + 40 := by
        have e1 : n + 1 = m + 10 := by omega
        have e2 : n - 5 = m + 4 := by omega
        rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hR : (n - 3) * (n - 9) = m * m + 6 * m := by
        have e1 : n - 3 = m + 6 := by omega
        have e2 : n - 9 = m := by omega
        rw [e1, e2, Nat.add_mul]
      rw [hL, hR]; omega
    have hsq2 := Nat.mul_lt_mul_of_lt_of_lt hlin hlin
    have hL2 : 5 * ((n + 1) * (n - 5)) * (5 * ((n + 1) * (n - 5))) =
        25 * ((n + 1) * (n - 5) * ((n + 1) * (n - 5))) := by
      have : (25 : Nat) = 5 * 5 := rfl
      rw [this]; ac_rfl
    have hR2 : 7 * ((n - 3) * (n - 9)) * (7 * ((n - 3) * (n - 9))) =
        49 * ((n - 3) * (n - 9) * ((n - 3) * (n - 9))) := by
      have : (49 : Nat) = 7 * 7 := rfl
      rw [this]; ac_rfl
    rw [hL2, hR2] at hsq2
    omega
