-- Prove2me | solution 1 for Young.Hybrid.prod_primeFactors_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:51.096343+00:00
-- url     : https://prove2.me/submissions/04c78964-f66e-4ca1-88f9-2669718667ae

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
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

theorem solution {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this
