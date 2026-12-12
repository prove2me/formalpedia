-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.exact_golden_regime_E0_ge_two_fifths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:11:23.300561+00:00
-- url     : https://prove2.me/submissions/b1a4089d-46aa-4e4d-9fd1-ca51369cdc61

import Theorems.hex_48.hex_a1.Thm_Airr_801954_SignedHermitianBN_int_mul4
import Theorems.hex_20.hex_61.Thm_Airr_801954_SignedHermitianBN_int_pow2_eq
import Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq

open Airr_801954.SignedHermitianBN Airr_801954 SignedHermitianBN

theorem solution (k : Int) (hk : 0 ≤ k) (hk_ub : k ≤ 1000) :
    let E0 : Int := 4000 + k
    let Phi : Int := 5237
    let D : Int := 10000
    E0 * (D - 2 * E0) ^ 2 < 2 * Phi * (Phi - E0) ^ 2 := by
  dsimp only
  have ha : 5237 - (4000 + k) = 1237 - k := by omega
  have hb : 10000 - 2 * (4000 + k) = 2000 - 2 * k := by omega
  rw [ha, hb, int_pow2_eq, int_pow2_eq, int_sub_sq, int_sub_sq]
  have h1 : (2 * k) * (2 * k) = 4 * (k * k) := by rw [int_mul4 2 k 2 k]; omega
  rw [h1]
  have h2 : k * (4 * (k * k)) = 4 * (k * k * k) := by
    rw [Int.mul_left_comm k 4 (k * k), ← Int.mul_assoc k k k]
  have h3 : 4000 * (4 * (k * k)) = 16000 * (k * k) := by rw [← Int.mul_assoc]; rfl
  have h5 : 2 * 5237 * (1237 * 1237 - 2 * (1237 * k) + k * k) =
            16026990106 - 25912676 * k + 10474 * (k * k) := by
    have c1 : (2 : Int) * 5237 = 10474 := by decide
    have c2 : (1237 : Int) * 1237 = 1530169 := by decide
    have c3 : 2 * (1237 * k) = 2474 * k := by omega
    rw [c1, c2, c3, Int.mul_add, Int.mul_sub]
    have c4 : 10474 * (2474 * k) = 25912676 * k := by rw [← Int.mul_assoc]; rfl
    rw [c4]; omega
  have h6 : (4000 + k) * (2000 * 2000 - 2 * (2000 * (2 * k)) + 4 * (k * k)) =
            16000000000 - 28000000 * k + 8000 * (k * k) + 4 * (k * k * k) := by
    have c1 : (2000 : Int) * 2000 = 4000000 := by decide
    have c2 : 2 * (2000 * (2 * k)) = 8000 * k := by omega
    rw [c1, c2, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, h2, h3]
    have c3 : k * (8000 * k) = 8000 * (k * k) := Int.mul_left_comm k 8000 k
    have c4 : 4000 * (8000 * k) = 32000000 * k := by rw [← Int.mul_assoc]; rfl
    rw [c3, c4]; omega
  have hquad : 2087324 + 2474 * k - 4 * (k * k) = (1000 - k) * (4 * k + 1526) + 561324 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have a : k * (4 * k) = 4 * (k * k) := Int.mul_left_comm k 4 k
    omega
  have hqpos : 0 ≤ (1000 - k) * (4 * k + 1526) + 561324 := by
    have h1p : 0 ≤ (1000 - k) * (4 * k + 1526) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hkterm : 0 ≤ k * (2087324 + 2474 * k - 4 * (k * k)) := by
    rw [hquad]
    exact Int.mul_nonneg hk hqpos
  have hkexp : k * (2087324 + 2474 * k - 4 * (k * k)) =
               2087324 * k + 2474 * (k * k) - 4 * (k * k * k) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_comm k 2087324, Int.mul_left_comm k 2474 k, h2]
  omega
