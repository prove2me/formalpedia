-- Prove2me | solution 1 for OV98.scaledINat_eq_scaledI
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:57:30.521274+00:00
-- url     : https://prove2.me/submissions/e6ba84cf-49cc-4b25-93ee-2095ff7ccd7f

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_d0.hex_4d.Thm_OV98_scaledINat_le_pow

open OV98

theorem solution (n m : Nat) (hm : m ≤ n) :
    (scaledINat n m : Int) = scaledI (n : Int) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hle : (k + 1) * scaledINat n k ≤ n ^ (k + 1) := by
      have h1 : scaledINat n k ≤ n ^ k := scaledINat_le_pow n k
      have h2 : (k + 1) * scaledINat n k ≤ (k + 1) * n ^ k := Nat.mul_le_mul_left (k + 1) h1
      have h3 : (k + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right (n ^ k) hm
      have hpow : n ^ (k + 1) = n * n ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact Nat.le_trans h2 h3
    simp only [scaledINat, scaledI]
    rw [Int.ofNat_sub hle, Int.natCast_pow, Int.natCast_mul, ih (by omega)]
