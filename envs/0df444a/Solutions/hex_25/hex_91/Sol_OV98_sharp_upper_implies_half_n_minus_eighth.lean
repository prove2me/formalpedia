-- Prove2me | solution 1 for OV98.sharp_upper_implies_half_n_minus_eighth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:59:16.500838+00:00
-- url     : https://prove2.me/submissions/1eee8577-1eaf-4b99-b3e1-163f43b43177

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_80.hex_15.Thm_OV98_int_pow_step

open OV98

theorem solution (n : Nat) (hn : 4 ≤ n) :
    ((n : Int) - 1) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 20) ≤
    4 * (4 * (n : Int) - 1) * (n : Int) ^ 3 := by
  have h1 : (4 : Int) ≤ (n : Int) := by exact_mod_cast hn
  have hfac :
      4 * (4 * (n : Int) - 1) * (n : Int) ^ 3 -
      ((n : Int) - 1) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 20) =
      ((n : Int) - 4) * ((n : Int) - 5) := by
    have hL : 4 * (4 * (n : Int) - 1) * (n : Int) ^ 3 = 16 * (n : Int) ^ 4 - 4 * (n : Int) ^ 3 := by
      rw [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc 4 4, Int.mul_assoc (4 * 4), ← int_pow_step]; rfl
    have hM : ((n : Int) - 1) * (16 * (n : Int) ^ 3 + 12 * (n : Int) ^ 2 + 11 * (n : Int) + 20) =
        16 * (n : Int) ^ 4 - 4 * (n : Int) ^ 3 - (n : Int) ^ 2 + 9 * (n : Int) - 20 := by
      rw [Int.sub_mul]
      simp only [Int.mul_add, Int.one_mul]
      have p4 : (n : Int) * (16 * (n : Int) ^ 3) = 16 * (n : Int) ^ 4 := by
        rw [Int.mul_left_comm, ← int_pow_step]
      have p3 : (n : Int) * (12 * (n : Int) ^ 2) = 12 * (n : Int) ^ 3 := by
        rw [Int.mul_left_comm, ← int_pow_step]
      have p2 : (n : Int) * (11 * (n : Int)) = 11 * (n : Int) ^ 2 := by
        rw [Int.mul_left_comm, Int.pow_succ, Int.pow_one]
      rw [p4, p3, p2]; omega
    have hR : ((n : Int) - 4) * ((n : Int) - 5) = (n : Int) ^ 2 - 9 * (n : Int) + 20 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.pow_succ, Int.pow_one]; omega
    rw [hL, hM, hR]; omega
  have hprod : 0 ≤ ((n : Int) - 4) * ((n : Int) - 5) := by
    if h4 : (n : Int) = 4 then
      rw [h4]; decide
    else
      exact Int.mul_nonneg (by omega) (by omega)
  omega
