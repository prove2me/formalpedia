-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_dl_2_exponent_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:02:31.164854+00:00
-- url     : https://prove2.me/submissions/f5a8c2bf-5b08-481c-93d4-0dc357833a2b

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP
import Theorems.hex_43.hex_17.Thm_DistanceLaplacianCore_pow2_ge_linear_bound

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (d - 2) + 1 + (d - 1) * (2 ^ d - 2 * d - 2) + d * (2 * d - 3)
      = (d - 1) * (2 ^ d - 1) - d := by
  have h := pow2_ge_linear_bound d hd
  have hsub : 2 ^ d - 2 * d - 2 + (2 * d + 1) = 2 ^ d - 1 := by omega
  have hmul : (d - 1) * (2 ^ d - 2 * d - 2) + (d - 1) * (2 * d + 1) = (d - 1) * (2 ^ d - 1) := by
    rw [← Nat.mul_add, hsub]
  have haux : (d - 1) * (2 * d + 1) + d + 1 = 2 * (d * d) := by
    have h1 : ∀ m : Nat, m * (2 * (m + 1) + 1) + (m + 1) + 1 = 2 * ((m + 1) * (m + 1)) := by
      intro m
      have hm1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [hm1, Nat.mul_add]
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      rw [hsq, Nat.mul_add, Nat.mul_add]
      have h2m : m * (2 * m) = 2 * (m * m) := by
        rw [Nat.mul_left_comm]
      omega
    have hdm1 : d = (d - 1) + 1 := by omega
    have hspec := h1 (d - 1)
    rw [← hdm1] at hspec
    exact hspec
  have haux2 : d * (2 * d - 3) + 3 * d = 2 * (d * d) := by
    have h3 : (2 * d - 3) + 3 = 2 * d := by omega
    calc
      d * (2 * d - 3) + 3 * d = d * (2 * d - 3) + d * 3 := by rw [Nat.mul_comm 3 d]
      _ = d * ((2 * d - 3) + 3) := by rw [← Nat.mul_add]
      _ = d * (2 * d) := by rw [h3]
      _ = 2 * (d * d) := by rw [Nat.mul_left_comm]
  have hge : d ≤ (d - 1) * (2 ^ d - 1) := by
    have h2 : 2 ≤ 2 ^ d - 1 := by omega
    have h3 : (d - 1) * 2 ≤ (d - 1) * (2 ^ d - 1) := Nat.mul_le_mul_left (d - 1) h2
    omega
  omega
