-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:02:01.941538+00:00
-- url     : https://prove2.me/submissions/8019adb8-45fc-4387-9565-c5922cfd5622

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_ad.hex_d7.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_int_mul_pow
import Theorems.hex_ea.hex_02.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_int_pow_mono_le
import Theorems.hex_d9.hex_a3.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_int_pow_nonneg

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (u S : Int) (hu : 0 ≤ u) (huS : u ≤ S) :
    0 ≤ 27 * S ^ 3 * (u ^ 2 + 3 * S ^ 2) * (3 * S ^ 2 - 2 * u ^ 2) ^ 2
        - 4 * (4 * S ^ 3 - u ^ 3) ^ 3 := by
  have hS : 0 ≤ S := by omega
  have h1 : (3 * S ^ 2 - 2 * u ^ 2) ^ 2 = 9 * S ^ 4 - 12 * S ^ 2 * u ^ 2 + 4 * u ^ 4 := by
    have hp2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
    rw [hp2 (3 * S^2 - 2 * u^2), Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 3 * S ^ 2 * (3 * S ^ 2) = 9 * S ^ 4 := by
      have h9 : (3 : Int) * 3 = 9 := rfl
      have hS4 : S ^ 2 * S ^ 2 = S ^ 4 := int_mul_pow S 2 2
      rw [← h9, ← hS4]; ac_rfl
    have a2 : 3 * S ^ 2 * (2 * u ^ 2) = 6 * (S ^ 2 * u ^ 2) := by
      have h6 : (3 : Int) * 2 = 6 := rfl; rw [← h6]; ac_rfl
    have a3 : 2 * u ^ 2 * (3 * S ^ 2) = 6 * (S ^ 2 * u ^ 2) := by
      have h6 : (2 : Int) * 3 = 6 := rfl; rw [← h6]; ac_rfl
    have a4 : 2 * u ^ 2 * (2 * u ^ 2) = 4 * u ^ 4 := by
      have h4 : (2 : Int) * 2 = 4 := rfl
      have hu4 : u ^ 2 * u ^ 2 = u ^ 4 := int_mul_pow u 2 2
      rw [← h4, ← hu4]; ac_rfl
    have a5 : 12 * S ^ 2 * u ^ 2 = 12 * (S ^ 2 * u ^ 2) := by ac_rfl
    omega
  have h2 : (u ^ 2 + 3 * S ^ 2) * (9 * S ^ 4 - 12 * S ^ 2 * u ^ 2 + 4 * u ^ 4) =
      27 * S ^ 6 - 27 * S ^ 4 * u ^ 2 + 4 * u ^ 6 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have p1 : u ^ 2 * (9 * S ^ 4) = 9 * (S ^ 4 * u ^ 2) := by ac_rfl
    have p2 : u ^ 2 * (12 * S ^ 2 * u ^ 2) = 12 * (S ^ 2 * u ^ 4) := by
      have hu4 : u ^ 2 * u ^ 2 = u ^ 4 := int_mul_pow u 2 2; rw [← hu4]; ac_rfl
    have p3 : u ^ 2 * (4 * u ^ 4) = 4 * u ^ 6 := by
      have hu6 : u ^ 2 * u ^ 4 = u ^ 6 := int_mul_pow u 2 4; rw [← hu6]; ac_rfl
    have p4 : 3 * S ^ 2 * (9 * S ^ 4) = 27 * S ^ 6 := by
      have h27 : (3 : Int) * 9 = 27 := rfl
      have hS6 : S ^ 2 * S ^ 4 = S ^ 6 := int_mul_pow S 2 4
      rw [← h27, ← hS6]; ac_rfl
    have p5 : 3 * S ^ 2 * (12 * S ^ 2 * u ^ 2) = 36 * (S ^ 4 * u ^ 2) := by
      have h36 : (3 : Int) * 12 = 36 := rfl
      have hS4 : S ^ 2 * S ^ 2 = S ^ 4 := int_mul_pow S 2 2
      rw [← h36, ← hS4]; ac_rfl
    have p6 : 3 * S ^ 2 * (4 * u ^ 4) = 12 * (S ^ 2 * u ^ 4) := by
      have h12 : (3 : Int) * 4 = 12 := rfl; rw [← h12]; ac_rfl
    have p7 : 27 * S ^ 4 * u ^ 2 = 27 * (S ^ 4 * u ^ 2) := by ac_rfl
    omega
  have h3 : (4 * S ^ 3 - u ^ 3) ^ 3 =
      64 * S ^ 9 - 48 * S ^ 6 * u ^ 3 + 12 * S ^ 3 * u ^ 6 - u ^ 9 := by
    have hp3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by simp [Int.pow_succ, Int.pow_zero]
    rw [hp3]
    have sq : (4 * S ^ 3 - u ^ 3) * (4 * S ^ 3 - u ^ 3) =
        16 * S ^ 6 - 8 * (S ^ 3 * u ^ 3) + u ^ 6 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have q1 : 4 * S ^ 3 * (4 * S ^ 3) = 16 * S ^ 6 := by
        have h16 : (4 : Int) * 4 = 16 := rfl
        have hS6 : S ^ 3 * S ^ 3 = S ^ 6 := int_mul_pow S 3 3
        rw [← h16, ← hS6]; ac_rfl
      have q2 : 4 * S ^ 3 * u ^ 3 = 4 * (S ^ 3 * u ^ 3) := by ac_rfl
      have q3 : u ^ 3 * (4 * S ^ 3) = 4 * (S ^ 3 * u ^ 3) := by ac_rfl
      have q4 : u ^ 3 * u ^ 3 = u ^ 6 := int_mul_pow u 3 3
      omega
    rw [sq, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have r1 : 16 * S ^ 6 * (4 * S ^ 3) = 64 * S ^ 9 := by
      have h64 : (16 : Int) * 4 = 64 := rfl
      have hS9 : S ^ 6 * S ^ 3 = S ^ 9 := int_mul_pow S 6 3
      rw [← h64, ← hS9]; ac_rfl
    have r2 : 8 * (S ^ 3 * u ^ 3) * (4 * S ^ 3) = 32 * (S ^ 6 * u ^ 3) := by
      have h32 : (8 : Int) * 4 = 32 := rfl
      have hS6 : S ^ 3 * S ^ 3 = S ^ 6 := int_mul_pow S 3 3
      rw [← h32, ← hS6]; ac_rfl
    have r3 : u ^ 6 * (4 * S ^ 3) = 4 * (S ^ 3 * u ^ 6) := by ac_rfl
    have r4 : 16 * S ^ 6 * u ^ 3 = 16 * (S ^ 6 * u ^ 3) := by ac_rfl
    have r5 : 8 * (S ^ 3 * u ^ 3) * u ^ 3 = 8 * (S ^ 3 * u ^ 6) := by
      have hu6 : u ^ 3 * u ^ 3 = u ^ 6 := int_mul_pow u 3 3; rw [← hu6]; ac_rfl
    have r6 : u ^ 6 * u ^ 3 = u ^ 9 := int_mul_pow u 6 3
    have r7 : 48 * S ^ 6 * u ^ 3 = 48 * (S ^ 6 * u ^ 3) := by ac_rfl
    have r8 : 12 * S ^ 3 * u ^ 6 = 12 * (S ^ 3 * u ^ 6) := by ac_rfl
    omega
  rw [h1, Int.mul_assoc (27 * S ^ 3), h2, h3]
  have h4 : 27 * S ^ 3 * (27 * S ^ 6 - 27 * S ^ 4 * u ^ 2 + 4 * u ^ 6) =
      729 * S ^ 9 - 729 * (S ^ 7 * u ^ 2) + 108 * (S ^ 3 * u ^ 6) := by
    rw [Int.mul_add, Int.mul_sub]
    have s1 : 27 * S ^ 3 * (27 * S ^ 6) = 729 * S ^ 9 := by
      have h729 : (27 : Int) * 27 = 729 := rfl
      have hS9 : S ^ 3 * S ^ 6 = S ^ 9 := int_mul_pow S 3 6
      rw [← h729, ← hS9]; ac_rfl
    have s2 : 27 * S ^ 3 * (27 * S ^ 4 * u ^ 2) = 729 * (S ^ 7 * u ^ 2) := by
      have h729 : (27 : Int) * 27 = 729 := rfl
      have hS7 : S ^ 3 * S ^ 4 = S ^ 7 := int_mul_pow S 3 4
      rw [← h729, ← hS7]; ac_rfl
    have s3 : 27 * S ^ 3 * (4 * u ^ 6) = 108 * (S ^ 3 * u ^ 6) := by
      have h108 : (27 : Int) * 4 = 108 := rfl; rw [← h108]; ac_rfl
    omega
  rw [h4]
  have hsu : 0 ≤ S - u := by omega
  have hle_mon : ∀ j : Nat, j ≤ 8 → S ^ (8 - j) * u ^ j ≤ S ^ 8 := by
    intro j hj
    have h1j : u ^ j ≤ S ^ j := int_pow_mono_le hu huS j
    have h2j : 0 ≤ S ^ (8 - j) := int_pow_nonneg hS (8 - j)
    have hdiff : 0 ≤ S ^ (8 - j) * (S ^ j - u ^ j) := Int.mul_nonneg h2j (by omega)
    rw [Int.mul_sub, int_mul_pow S (8 - j) j, Nat.sub_add_cancel hj] at hdiff
    omega
  have m2 := hle_mon 2 (by decide)
  have m3 := hle_mon 3 (by decide)
  have m4 := hle_mon 4 (by decide)
  have m5 := hle_mon 5 (by decide)
  have m6 := hle_mon 6 (by decide)
  have m7 := hle_mon 7 (by decide)
  have m8 := hle_mon 8 (by decide)
  have m0 : 0 ≤ S ^ 8 := int_pow_nonneg hS 8
  have m1 : 0 ≤ S ^ 7 * u := Int.mul_nonneg (int_pow_nonneg hS 7) hu
  simp only [Nat.reduceSub, Int.pow_zero, Int.one_mul, Int.pow_one] at m2 m3 m4 m5 m6 m7 m8
  have step : ∀ a b : Nat, (S - u) * (S ^ a * u ^ b) = S ^ (a + 1) * u ^ b - S ^ a * u ^ (b + 1) := by
    intro a b
    rw [Int.sub_mul]
    have p1 : S * (S ^ a * u ^ b) = S ^ (a + 1) * u ^ b := by
      rw [Int.pow_succ]; ac_rfl
    have p2 : u * (S ^ a * u ^ b) = S ^ a * u ^ (b + 1) := by
      rw [Int.pow_succ]; ac_rfl
    omega
  have t1 : S ^ 9 - S ^ 7 * u ^ 2 = (S - u) * (S ^ 8 + S ^ 7 * u) := by
    have s80 := step 8 0; simp only [Nat.reduceAdd, Int.pow_zero, Int.mul_one, Int.pow_one] at s80
    have s71 := step 7 1; simp only [Nat.reduceAdd, Int.pow_one] at s71
    rw [Int.mul_add, s80, s71]; omega
  have t2 : S ^ 7 * u ^ 2 - S ^ 6 * u ^ 3 = (S - u) * (S ^ 6 * u ^ 2) := by
    have s62 := step 6 2; simp only [Nat.reduceAdd] at s62; exact s62.symm
  have t3 : S ^ 7 * u ^ 2 - S ^ 3 * u ^ 6 =
      (S - u) * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5) := by
    have s62 := step 6 2; have s53 := step 5 3; have s44 := step 4 4; have s35 := step 3 5
    simp only [Nat.reduceAdd] at s62 s53 s44 s35
    rw [Int.mul_add, Int.mul_add, Int.mul_add, s62, s53, s44, s35]; omega
  have t4 : S ^ 7 * u ^ 2 - u ^ 9 =
      (S - u) * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5
        + S ^ 2 * u ^ 6 + S * u ^ 7 + u ^ 8) := by
    have s62 := step 6 2; have s53 := step 5 3; have s44 := step 4 4
    have s35 := step 3 5; have s26 := step 2 6
    have st1 := step 1 7; have st0 := step 0 8
    simp only [Nat.reduceAdd, Int.pow_one] at s62 s53 s44 s35 s26 st1
    simp only [Nat.reduceAdd, Int.pow_zero, Int.one_mul, Int.pow_one] at st0
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [s62, s53, s44, s35, s26, st1, st0]; omega
  have hQ : 0 ≤ 473 * (S ^ 8 + S ^ 7 * u)
      - 192 * (S ^ 6 * u ^ 2)
      - 60 * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5)
      - 4 * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5
             + S ^ 2 * u ^ 6 + S * u ^ 7 + u ^ 8) := by omega
  have hprod : 0 ≤ (S - u) * (473 * (S ^ 8 + S ^ 7 * u)
      - 192 * (S ^ 6 * u ^ 2)
      - 60 * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5)
      - 4 * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5
             + S ^ 2 * u ^ 6 + S * u ^ 7 + u ^ 8)) := Int.mul_nonneg hsu hQ
  have hcomb : (S - u) * (473 * (S ^ 8 + S ^ 7 * u)
      - 192 * (S ^ 6 * u ^ 2)
      - 60 * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5)
      - 4 * (S ^ 6 * u ^ 2 + S ^ 5 * u ^ 3 + S ^ 4 * u ^ 4 + S ^ 3 * u ^ 5
             + S ^ 2 * u ^ 6 + S * u ^ 7 + u ^ 8)) =
      473 * (S ^ 9 - S ^ 7 * u ^ 2) - 192 * (S ^ 7 * u ^ 2 - S ^ 6 * u ^ 3)
      - 60 * (S ^ 7 * u ^ 2 - S ^ 3 * u ^ 6) - 4 * (S ^ 7 * u ^ 2 - u ^ 9) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : ∀ (c x : Int), (S - u) * (c * x) = c * ((S - u) * x) := fun _ _ => by ac_rfl
    rw [c1 473, c1 192, c1 60, c1 4, ← t1, ← t2, ← t3, ← t4]
  have hfinal_eq :
      729 * S ^ 9 - 729 * (S ^ 7 * u ^ 2) + 108 * (S ^ 3 * u ^ 6)
      - 4 * (64 * S ^ 9 - 48 * S ^ 6 * u ^ 3 + 12 * S ^ 3 * u ^ 6 - u ^ 9) =
      473 * (S ^ 9 - S ^ 7 * u ^ 2) - 192 * (S ^ 7 * u ^ 2 - S ^ 6 * u ^ 3)
      - 60 * (S ^ 7 * u ^ 2 - S ^ 3 * u ^ 6) - 4 * (S ^ 7 * u ^ 2 - u ^ 9) := by
    have p1 : 48 * S ^ 6 * u ^ 3 = 48 * (S ^ 6 * u ^ 3) := by ac_rfl
    have p2 : 12 * S ^ 3 * u ^ 6 = 12 * (S ^ 3 * u ^ 6) := by ac_rfl
    omega
  rw [hfinal_eq, ← hcomb]
  exact hprod
