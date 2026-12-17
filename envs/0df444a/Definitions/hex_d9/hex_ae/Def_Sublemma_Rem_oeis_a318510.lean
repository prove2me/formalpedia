-- Prove2me | Definitions.hex_d9.hex_ae.Def_Sublemma_Rem_oeis_a318510
-- name    : Sublemma_Rem_oeis_a318510
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:24.064315+00:00
-- url     : https://prove2.me/theorems/d9aee23d-f3f2-5ef9-bf6d-12dceefdd830
-- title:
--   Helpers for oeis:a318510
-- statement:
--   Lean definitions for OEIS A318510: the sequence preserves the 2-adic valuation of n.
--
--   Source: https://oeis.org/A318510
-- source:
--   https://oeis.org/A318510

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Stern's diatomic series A002487. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- The least prime greater than `p`; for `p = prime(k)` this is `prime(k+1)`. -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- A318510: completely multiplicative with `a(prime(k)) = A002487(prime(k+1))`. -/
def a (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, stern (nextPrime p) ^ n.factorization p

end Problem


