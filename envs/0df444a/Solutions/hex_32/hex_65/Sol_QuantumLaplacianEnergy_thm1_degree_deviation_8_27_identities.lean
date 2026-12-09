-- Prove2me | solution 1 for QuantumLaplacianEnergy.thm1_degree_deviation_8_27_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:55:44.484041+00:00
-- url     : https://prove2.me/submissions/fa427116-fd18-4f33-ab77-d7c193b51be0

import Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5
import Theorems.hex_f2.hex_98.Thm_QuantumLaplacianEnergy_int_sq_nonneg

open QuantumLaplacianEnergy QuantumLaplacianEnergy.ZGauss

theorem solution
    (n k eA eAB eB : Int) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    (4 * (n * n * n) - 27 * (k * k) * (n - k) = (3 * k - 2 * n) * (3 * k - 2 * n) * (n + 3 * k)) ∧
    (0 ≤ 4 * (n * n * n) - 27 * (k * k) * (n - k)) ∧
    ((n - k) * (2 * eA + eAB) - k * (2 * eB + eAB) =
      2 * ((n - k) * eA) + (n - 2 * k) * eAB - 2 * (k * eB)) := by
  have h1 : 4 * (n * n * n) - 27 * (k * k) * (n - k) =
      (3 * k - 2 * n) * (3 * k - 2 * n) * (n + 3 * k) := by
    have e1 : (3 * k - 2 * n) * (3 * k - 2 * n) =
        9 * (k * k) - 12 * (k * n) + 4 * (n * n) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : 3 * k * (3 * k) = 9 * (k * k) := by
        rw [Int.mul_assoc, Int.mul_left_comm k 3 k, ← Int.mul_assoc]; rfl
      have a2 : 3 * k * (2 * n) = 6 * (k * n) := by
        rw [Int.mul_assoc, Int.mul_left_comm k 2 n, ← Int.mul_assoc]; rfl
      have a3 : 2 * n * (3 * k) = 6 * (k * n) := by
        rw [Int.mul_assoc, Int.mul_left_comm n 3 k, Int.mul_comm n k, ← Int.mul_assoc]; rfl
      have a4 : 2 * n * (2 * n) = 4 * (n * n) := by
        rw [Int.mul_assoc, Int.mul_left_comm n 2 n, ← Int.mul_assoc]; rfl
      rw [a1, a2, a3, a4]; omega
    rw [e1, Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_sub]
    have b1 : 9 * (k * k) * n = 9 * (k * k * n) := by rw [Int.mul_assoc]
    have b2 : 12 * (k * n) * n = 12 * (k * (n * n)) := by
      rw [Int.mul_assoc, Int.mul_assoc]
    have b3 : 4 * (n * n) * n = 4 * (n * n * n) := by rw [Int.mul_assoc]
    have b4 : 9 * (k * k) * (3 * k) = 27 * (k * k * k) := by
      rw [Int.mul_assoc, Int.mul_left_comm (k * k) 3 k, ← Int.mul_assoc]; rfl
    have b5 : 12 * (k * n) * (3 * k) = 36 * (k * k * n) := by
      rw [Int.mul_assoc, Int.mul_left_comm (k * n) 3 k, ← Int.mul_assoc]
      have : k * n * k = k * k * n := by rw [Int.mul_right_comm]
      rw [this]; rfl
    have b6 : 4 * (n * n) * (3 * k) = 12 * (k * (n * n)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (n * n) 3 k, Int.mul_comm (n * n) k, ← Int.mul_assoc]; rfl
    have b7 : 27 * (k * k) * n = 27 * (k * k * n) := by rw [Int.mul_assoc]
    have b8 : 27 * (k * k) * k = 27 * (k * k * k) := by rw [Int.mul_assoc]
    rw [b1, b2, b3, b4, b5, b6, b7, b8]; omega
  have h2 : 0 ≤ 4 * (n * n * n) - 27 * (k * k) * (n - k) := by
    rw [h1]
    exact Int.mul_nonneg (int_sq_nonneg (3 * k - 2 * n)) (by omega)
  have h3 : (n - k) * (2 * eA + eAB) - k * (2 * eB + eAB) =
      2 * ((n - k) * eA) + (n - 2 * k) * eAB - 2 * (k * eB) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm (n - k) 2 eA, Int.mul_left_comm k 2 eB]
    have hc : (n - k) * eAB - k * eAB = (n - 2 * k) * eAB := by
      rw [← Int.sub_mul]
      have hd : n - k - k = n - 2 * k := by omega
      rw [hd]
    omega
  exact ⟨h1, h2, h3⟩
