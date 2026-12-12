-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.weighted_amgm_homogeneous_all_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:27:48.212947+00:00
-- url     : https://prove2.me/submissions/4aabac93-d956-4a6e-bcde-7cacffd81d69

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_20.hex_13.Thm_PEnergyVectorChromaticSharp_bernoulli_hom
import Theorems.hex_53.hex_a1.Thm_PEnergyVectorChromaticSharp_int_mul_pow
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg
import Theorems.hex_f9.hex_e3.Thm_PEnergyVectorChromaticSharp_int_pow_pos

open PEnergyVectorChromaticSharp

theorem solution (c : Nat) (hc : 1 ≤ c) (X Y : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∀ a : Nat,
      (((a + c : Nat) : Int) ^ (a + c)) * (X ^ a) * (Y ^ c) ≤
        ((a : Int) * X + (c : Int) * Y) ^ (a + c)
  | 0 => by
      simp only [Nat.zero_add, Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.pow_zero, Int.mul_one]
      rw [int_mul_pow (c : Int) Y c]; exact Int.le_refl _
  | a + 1 => by
      have ih := solution c hc X Y hX hY a
      let b : Nat := a + c
      have hb_pos : 0 < (b : Int) := by dsimp [b]; omega
      let S : Int := (a : Int) * X + (c : Int) * Y
      have hS0 : 0 ≤ S := Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg a) hX)
        (Int.mul_nonneg (Int.natCast_nonneg c) hY)
      have hSX : 0 ≤ S + X := Int.add_nonneg hS0 hX
      have hA0 : 0 ≤ ((b + 1 : Nat) : Int) * S := Int.mul_nonneg (Int.natCast_nonneg (b + 1)) hS0
      have hAB_eq : ((b + 1 : Nat) : Int) * S + ((b : Int) * X - S) = (b : Int) * (S + X) := by
        have hc1 : ((b + 1 : Nat) : Int) = (b : Int) + 1 := Int.natCast_add b 1
        rw [hc1, Int.add_mul (b : Int) 1 S, Int.one_mul, Int.mul_add (b : Int) S X]; omega
      have hAB0 : 0 ≤ ((b + 1 : Nat) : Int) * S + ((b : Int) * X - S) := by
        rw [hAB_eq]; exact Int.mul_nonneg (by omega) hSX
      have hbern := bernoulli_hom (((b + 1 : Nat) : Int) * S) ((b : Int) * X - S) hA0 hAB0 b
      rw [hAB_eq] at hbern
      have hbern_lhs :
          (((b + 1 : Nat) : Int) * S) ^ (b + 1)
            + ((b + 1 : Nat) : Int) * (((b + 1 : Nat) : Int) * S) ^ b * ((b : Int) * X - S)
          = ((b + 1 : Nat) : Int) ^ (b + 1) * (b : Int) * S ^ b * X := by
        rw [Int.pow_succ (((b + 1 : Nat) : Int) * S) b, int_mul_pow ((b + 1 : Nat) : Int) S b,
            Int.pow_succ ((b + 1 : Nat) : Int) b]
        simp only [Int.mul_sub]
        have t1 : ((b + 1 : Nat) : Int) ^ b * S ^ b * (((b + 1 : Nat) : Int) * S) =
            ((b + 1 : Nat) : Int) ^ b * ((b + 1 : Nat) : Int) * S ^ b * S := by ac_rfl
        have t2 : ((b + 1 : Nat) : Int) * (((b + 1 : Nat) : Int) ^ b * S ^ b) * ((b : Int) * X) =
            ((b + 1 : Nat) : Int) ^ b * ((b + 1 : Nat) : Int) * (b : Int) * S ^ b * X := by ac_rfl
        have t3 : ((b + 1 : Nat) : Int) * (((b + 1 : Nat) : Int) ^ b * S ^ b) * S =
            ((b + 1 : Nat) : Int) ^ b * ((b + 1 : Nat) : Int) * S ^ b * S := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hbern_lhs, int_mul_pow (b : Int) (S + X) (b + 1), Int.pow_succ (b : Int) b] at hbern
      have hstep_b : ((b + 1 : Nat) : Int) ^ (b + 1) * S ^ b * X ≤ (b : Int) ^ b * (S + X) ^ (b + 1) := by
        have hre1 : ((b + 1 : Nat) : Int) ^ (b + 1) * (b : Int) * S ^ b * X =
            (b : Int) * (((b + 1 : Nat) : Int) ^ (b + 1) * S ^ b * X) := by ac_rfl
        have hre2 : (b : Int) ^ b * (b : Int) * (S + X) ^ (b + 1) =
            (b : Int) * ((b : Int) ^ b * (S + X) ^ (b + 1)) := by ac_rfl
        rw [hre1, hre2] at hbern
        exact Int.le_of_mul_le_mul_left hbern hb_pos
      have hcoeff_nn : 0 ≤ ((b + 1 : Nat) : Int) ^ (b + 1) * X :=
        Int.mul_nonneg (int_pow_nonneg _ (Int.natCast_nonneg (b + 1)) (b + 1)) hX
      have hplug := Int.mul_le_mul_of_nonneg_left ih hcoeff_nn
      have hre_plug_r : ((b + 1 : Nat) : Int) ^ (b + 1) * X * S ^ b =
          ((b + 1 : Nat) : Int) ^ (b + 1) * S ^ b * X := by ac_rfl
      rw [hre_plug_r] at hplug
      have hchain := Int.le_trans hplug hstep_b
      have hbb_pos : 0 < (b : Int) ^ b := int_pow_pos (by omega) b
      have hre_lhs : ((b + 1 : Nat) : Int) ^ (b + 1) * X * (((b : Int) ^ b) * X ^ a * Y ^ c) =
          (b : Int) ^ b * (((b + 1 : Nat) : Int) ^ (b + 1) * X ^ (a + 1) * Y ^ c) := by
        rw [Int.pow_succ X a]; ac_rfl
      rw [hre_lhs] at hchain
      have hdone := Int.le_of_mul_le_mul_left hchain hbb_pos
      have hS_eq : S + X = ((a + 1 : Nat) : Int) * X + (c : Int) * Y := by
        dsimp [S]
        rw [Int.add_mul (a : Int) 1 X, Int.one_mul]; omega
      have hb_eq : b + 1 = a + 1 + c := by dsimp [b]; omega
      rw [hS_eq, hb_eq] at hdone
      exact hdone
