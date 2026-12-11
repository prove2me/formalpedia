-- Prove2me | solution 1 for TapeMulV2.newtonStep_ge_isqrt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:04:07.409019+00:00
-- url     : https://prove2.me/submissions/a8efee68-7d1b-4b77-8968-3a41554cbd13

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_5c.hex_9c.Thm_TapeMulV2_nat_sq_add_ge_two_mul

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N s r : Nat) (hs : 0 < s) (hr : r * r ≤ N) :
    r ≤ newtonStep N s := by
  unfold newtonStep
  have h1 : 2 * r * s ≤ s * s + N := by
    have hsq := nat_sq_add_ge_two_mul r s
    have : 2 * r * s = 2 * (r * s) := Nat.mul_assoc 2 r s
    omega
  have hdiv : 2 * r ≤ s + N / s := by
    match Nat.lt_or_ge (s + N / s) (2 * r) with
    | Or.inr hle => exact hle
    | Or.inl hgt =>
        have hle : s + N / s + 1 ≤ 2 * r := hgt
        have hmul : (s + N / s + 1) * s ≤ 2 * r * s := Nat.mul_le_mul_right s hle
        have hrem : N < (N / s + 1) * s := by
          have hdm := Nat.div_add_mod N s
          have hmlt := Nat.mod_lt N hs
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / s) s]
          omega
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hmul
        rw [Nat.add_mul, Nat.one_mul] at hrem
        omega
  omega
