-- Prove2me | solution 1 for MagneticSquareEnergy.thm7_discrete_real_frustration_gap_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:36:21.465812+00:00
-- url     : https://prove2.me/submissions/682f138a-6208-455c-bc7d-2db961a56e7a

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution (n : Int) (hn : 4 ≤ n) :
    let d := n + 2
    let s0_num := (n + 3) * d - 16
    let L_num := (n - 1) * d - 4
    let M_num := (n + 1) * d - 8
    (M_num - L_num = 2 * n) ∧
    (M_num * M_num - (n - 1) * d * s0_num = 4 * (n - 2) * (n - 2)) ∧
    (n * (n - 1) * d * d - d * s0_num - (L_num * L_num + (2 * n) * (2 * n)) = 8 * (n - 2)) ∧
    (2 * n * (n - 1) * d - (n + 1) * s0_num = (n - 4) * (n * n) + n + 10) ∧
    (0 < 4 * (n - 2) * (n - 2)) ∧
    (0 < 8 * (n - 2)) ∧
    (0 < (n - 4) * (n * n) + n + 10) := by
  dsimp only
  have h1 : ((n + 1) * (n + 2) - 8) - ((n - 1) * (n + 2) - 4) = 2 * n := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.one_mul]
    have := Int.mul_comm n 2
    omega
  have h2 : ((n + 1) * (n + 2) - 8) * ((n + 1) * (n + 2) - 8) -
      (n - 1) * (n + 2) * ((n + 3) * (n + 2) - 16) = 4 * (n - 2) * (n - 2) := by
    have hM : (n + 1) * (n + 2) - 8 = n * n + 3 * n - 6 := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul]
      have := Int.mul_comm n 2; omega
    have hA : (n - 1) * (n + 2) = n * n + n - 2 := by
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul]
      have := Int.mul_comm n 2; omega
    have hB : (n + 3) * (n + 2) - 16 = n * n + 5 * n - 10 := by
      simp only [Int.add_mul, Int.mul_add]
      have := Int.mul_comm n 2; omega
    have hR : 4 * (n - 2) * (n - 2) = 4 * (n * n) - 16 * n + 16 := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have := Int.mul_comm n 2; omega
    rw [hM, hA, hB, hR]
    -- Write t = n^2, reduce everything to linear combination of t^2, t*n, t, n, 1
    generalize ht : n * n = t
    have htn : t * n = n * t := Int.mul_comm t n
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have c1 : t * (3 * n) = 3 * (t * n) := by rw [← Int.mul_assoc, Int.mul_comm t 3, Int.mul_assoc]
    have c2 : (3 * n) * t = 3 * (t * n) := by rw [Int.mul_assoc, Int.mul_comm n t]
    have c3 : t * (5 * n) = 5 * (t * n) := by rw [← Int.mul_assoc, Int.mul_comm t 5, Int.mul_assoc]
    have c4 : (5 * n) * t = 5 * (t * n) := by rw [Int.mul_assoc, Int.mul_comm n t]
    have c5 : (3 * n) * (3 * n) = 9 * t := by
      rw [← ht, Int.mul_assoc, Int.mul_comm n (3 * n), Int.mul_assoc, ← Int.mul_assoc 3 3]; rfl
    have c6 : n * (5 * n) = 5 * t := by
      rw [← ht, ← Int.mul_assoc, Int.mul_comm n 5, Int.mul_assoc]
    have c8 : t * 6 = 6 * t := Int.mul_comm t 6
    have c9 : t * 10 = 10 * t := Int.mul_comm t 10
    have c10 : (3 * n) * 6 = 18 * n := by rw [Int.mul_assoc]; omega
    have c11 : n * 10 = 10 * n := Int.mul_comm n 10
    omega
  have h3 : n * (n - 1) * (n + 2) * (n + 2) - (n + 2) * ((n + 3) * (n + 2) - 16) -
      (((n - 1) * (n + 2) - 4) * ((n - 1) * (n + 2) - 4) + (2 * n) * (2 * n)) = 8 * (n - 2) := by
    have hL : (n - 1) * (n + 2) - 4 = n * n + n - 6 := by
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul]; have := Int.mul_comm n 2; omega
    have hS : (n + 3) * (n + 2) - 16 = n * n + 5 * n - 10 := by
      simp only [Int.add_mul, Int.mul_add]; have := Int.mul_comm n 2; omega
    have hD : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
      simp only [Int.add_mul, Int.mul_add]; have := Int.mul_comm n 2; omega
    have hP : n * (n - 1) * (n + 2) * (n + 2) = (n * n - n) * (n * n + 4 * n + 4) := by
      rw [Int.mul_assoc (n * (n - 1)), hD, Int.mul_sub, Int.mul_one]
    rw [hP, hL, hS]
    generalize ht : n * n = t
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have c1 : t * (4 * n) = 4 * (t * n) := by rw [← Int.mul_assoc, Int.mul_comm t 4, Int.mul_assoc]
    have c2 : n * t = t * n := Int.mul_comm n t
    have c3 : n * (4 * n) = 4 * t := by rw [← ht, ← Int.mul_assoc, Int.mul_comm n 4, Int.mul_assoc]
    have c4 : n * (5 * n) = 5 * t := by rw [← ht, ← Int.mul_assoc, Int.mul_comm n 5, Int.mul_assoc]
    have c5 : (2 * n) * (2 * n) = 4 * t := by
      rw [← ht, Int.mul_assoc, Int.mul_comm n (2 * n), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
    have c6 : t * 4 = 4 * t := Int.mul_comm t 4
    have c7 : t * 6 = 6 * t := Int.mul_comm t 6
    have c8 : n * 4 = 4 * n := Int.mul_comm n 4
    have c9 : n * 6 = 6 * n := Int.mul_comm n 6
    have c10 : n * 10 = 10 * n := Int.mul_comm n 10
    omega
  have h4 : 2 * n * (n - 1) * (n + 2) - (n + 1) * ((n + 3) * (n + 2) - 16) =
      (n - 4) * (n * n) + n + 10 := by
    have hS : (n + 3) * (n + 2) - 16 = n * n + 5 * n - 10 := by
      simp only [Int.add_mul, Int.mul_add]; have := Int.mul_comm n 2; omega
    rw [hS]
    have hL : 2 * n * (n - 1) * (n + 2) = 2 * n * (n * n + n - 2) := by
      rw [Int.mul_assoc (2 * n)]
      congr 1
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul]; have := Int.mul_comm n 2; omega
    rw [hL]
    generalize ht : n * n = t
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.one_mul]
    have c1 : (2 * n) * t = 2 * (n * t) := Int.mul_assoc 2 n t
    have c2 : (2 * n) * n = 2 * t := by rw [Int.mul_assoc, ht]
    have c3 : n * (5 * n) = 5 * t := by rw [← ht, ← Int.mul_assoc, Int.mul_comm n 5, Int.mul_assoc]
    have c4 : n * 10 = 10 * n := Int.mul_comm n 10
    have c5 : (2 * n) * 2 = 4 * n := by omega
    omega
  have hpos1 : 0 < 4 * (n - 2) * (n - 2) := by
    have ha : 0 < n - 2 := by omega
    have hb : 0 < 4 * (n - 2) := by omega
    exact Int.mul_pos hb ha
  have hpos2 : 0 < 8 * (n - 2) := by omega
  have hpos3 : 0 < (n - 4) * (n * n) + n + 10 := by
    have hnn1 : 0 ≤ n - 4 := by omega
    have hnn2 : 0 ≤ n * n := Int.mul_nonneg (by omega) (by omega)
    have hnn3 : 0 ≤ (n - 4) * (n * n) := Int.mul_nonneg hnn1 hnn2
    omega
  exact ⟨h1, h2, h3, h4, hpos1, hpos2, hpos3⟩
