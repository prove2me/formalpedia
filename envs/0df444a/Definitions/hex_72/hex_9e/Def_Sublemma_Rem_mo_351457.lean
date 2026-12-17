-- Prove2me | Definitions.hex_72.hex_9e.Def_Sublemma_Rem_mo_351457
-- name    : Sublemma_Rem_mo_351457
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:05.607487+00:00
-- url     : https://prove2.me/theorems/729ec8a8-eb7b-5cd9-afed-98ae1882dfcb
-- title:
--   Helpers for mo:351457
-- statement:
--   Lean definitions for Primes p with gcd(p, S(p)) > 1, where S is the sum of remainders.
--
--   Source: https://mathoverflow.net/questions/351457
-- source:
--   https://mathoverflow.net/questions/351457

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The sum of remainders S(n) = sum over 1 <= k <= n of n mod k. -/
def S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, n % k

end Problem


