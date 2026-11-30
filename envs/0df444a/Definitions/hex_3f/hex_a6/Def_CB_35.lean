-- Prove2me | Definitions.hex_3f.hex_a6.Def_CB_35
-- name    : CB_35
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:32:38.02767+00:00
-- url     : https://prove2.me/theorems/3fa6eb28-f2cb-54c1-a29f-e3e538e59a07
-- title:
--   Coordinating Boundaries library, part 35
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.TOP.Tz` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib

section
namespace CoordBoundaries.Throughput.TopTz
theorem xor_aux (a H : ℕ) :
    (2 ^ a * (2 * H + 1)) ^^^ (2 ^ a * (2 * H + 1) - 1) = 2 ^ (a + 1) - 1 := by
  have hk : 2 ^ a * (2 * H + 1) = 2 ^ (a + 1) * H + 2 ^ a := by ring
  have hk1 : 2 ^ a * (2 * H + 1) - 1 = 2 ^ (a + 1) * H + (2 ^ a - 1) := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [hk]; omega
  have h1 : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ a - 1 < 2 ^ (a + 1) := by omega
  rw [hk1, hk]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hi : i < a + 1
  · simp only [hi, if_true, decide_true]
    by_cases hia : i = a
    · subst hia; simp
    · have : i < a := by omega
      simp [this, Ne.symm hia]
  · simp [hi]
theorem log_aux (a : ℕ) : Nat.log 2 (2 ^ (a + 1) - 1) = a := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  · have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
theorem tz_formula (a H : ℕ) :
    Nat.log 2 ((2 ^ a * (2 * H + 1)) ^^^ (2 ^ a * (2 * H + 1) - 1)) = a := by
  rw [xor_aux, log_aux]
end CoordBoundaries.Throughput.TopTz
end


