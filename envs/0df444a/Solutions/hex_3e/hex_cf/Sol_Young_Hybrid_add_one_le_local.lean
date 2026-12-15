-- Prove2me | solution 1 for Young.Hybrid.add_one_le_local
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:09.165568+00:00
-- url     : https://prove2.me/submissions/b1fc7c26-8980-4a88-99f4-94fb44b2f86c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Theorems.hex_50.hex_fa.Thm_Young_Hybrid_add_one_le_two_rpow
import Mathlib

/-!
# The divisor bound `τ(n) ≪_ε n^ε`

`card_divisors_le_rpow`: for every `ε > 0` there is `C` with `#n.divisors ≤ C n^ε` for all
`n ≥ 1`. The proof is the usual one: `τ(n) / n^ε = ∏_{p^a ∥ n} (a + 1) / p^{aε}`; a factor is at
most `1` when `p^ε ≥ 2`, and at most `c = 1 + 1/(ε log 2)` otherwise, and there are at most
`2^{1/ε} + 1` primes with `p^ε < 2`.
-/

open Finset Real

namespace Young.Hybrid











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- The local factor bound: `a + 1 ≤ c_p · p^{aε}`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤ (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else 1 + 1 / (ε * log 2)) *
      ((p : ℝ) ^ a) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow : ((p : ℝ) ^ a) ^ ε = ((p : ℝ) ^ ε) ^ a := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by linarith), ← rpow_mul (by linarith),
      mul_comm]
  split_ifs with h
  · rw [one_mul, hpow]
    have h1 : ((2 : ℝ)) ^ a ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) h a
    have h2 : (a : ℝ) + 1 ≤ 2 ^ a := by
      have : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      exact_mod_cast this
    linarith
  · refine (add_one_le_two_rpow hε a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← rpow_natCast, ← rpow_mul (by linarith)]
    exact rpow_le_rpow (by norm_num) hp2 (by positivity)
