-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.bernoulli_hom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:27:31.782025+00:00
-- url     : https://prove2.me/submissions/26f4deed-3acb-4ab3-80b2-ae224c964c19

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg
import Theorems.hex_a5.hex_ce.Thm_PEnergyVectorChromaticSharp_int_sq_nonneg

open PEnergyVectorChromaticSharp

theorem solution (A B : Int) (hA : 0 ≤ A) (hAB : 0 ≤ A + B) :
    ∀ n : Nat, A ^ (n + 1) + ((n + 1 : Nat) : Int) * A ^ n * B ≤ (A + B) ^ (n + 1)
  | 0 => by
      have h1 : A ^ 1 = A := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h2 : (A + B) ^ 1 = A + B := by rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [h1, h2, Int.pow_zero]; omega
  | n + 1 => by
      have ih := solution A B hA hAB n
      have hstep := Int.mul_le_mul_of_nonneg_right ih hAB
      have hpow_rhs : (A + B) ^ (n + 1) * (A + B) = (A + B) ^ (n + 1 + 1) := (Int.pow_succ (A + B) (n + 1)).symm
      rw [hpow_rhs] at hstep
      have hB2 : 0 ≤ ((n + 1 : Nat) : Int) * A ^ n * (B * B) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (n + 1)) (int_pow_nonneg A hA n)) (int_sq_nonneg B)
      have hexp :
          (A ^ (n + 1) + ((n + 1 : Nat) : Int) * A ^ n * B) * (A + B)
          = A ^ (n + 1 + 1) + ((n + 1 + 1 : Nat) : Int) * A ^ (n + 1) * B
            + ((n + 1 : Nat) : Int) * A ^ n * (B * B) := by
        have hcast : ((n + 1 + 1 : Nat) : Int) = ((n + 1 : Nat) : Int) + 1 := Int.natCast_add (n + 1) 1
        rw [hcast, Int.pow_succ A (n + 1), Int.pow_succ A n]
        simp only [Int.add_mul, Int.mul_add, Int.one_mul]
        have t1 : ((n + 1 : Nat) : Int) * A ^ n * B * A = ((n + 1 : Nat) : Int) * (A ^ n * A) * B := by ac_rfl
        have t2 : ((n + 1 : Nat) : Int) * A ^ n * B * B = ((n + 1 : Nat) : Int) * A ^ n * (B * B) := by ac_rfl
        rw [t1, t2]; omega
      omega
