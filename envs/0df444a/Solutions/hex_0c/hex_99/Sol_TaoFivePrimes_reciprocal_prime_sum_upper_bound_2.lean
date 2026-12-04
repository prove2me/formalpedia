-- Prove2me | solution 2 for TaoFivePrimes.reciprocal_prime_sum_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T06:55:06.725116+00:00
-- url     : https://prove2.me/submissions/9a8d2608-393d-438d-b04b-904bb7bb18c7

import Mathlib
import Theorems.hex_d6.hex_48.Thm_TaoFivePrimes_reciprocal_prime_sum_upper_bound_strict

set_option autoImplicit false

theorem solution (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) ≤
      Real.log (Real.log x) + Real.eulerMascheroniConstant +
        (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        Real.log (1 + 1 / (2 * (Real.log x) ^ 2)) :=
  le_of_lt (TaoFivePrimes.reciprocal_prime_sum_upper_bound_strict x hx)
