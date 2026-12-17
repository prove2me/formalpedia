-- Prove2me | Definitions.hex_40.hex_4c.Def_Sublemma_Rem_oeis_a140508
-- name    : Sublemma_Rem_oeis_a140508
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:36.064286+00:00
-- url     : https://prove2.me/theorems/404c9fe5-7082-5f6e-9ba9-f9a966565007
-- title:
--   Helpers for oeis:a140508
-- statement:
--   Lean definitions for A140508: Mobius transform applied twice to A001414..
--
--   Source: https://oeis.org/A140508
-- source:
--   https://oeis.org/A140508

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A001414: the sum of the prime factors of n, counted with repetition. -/
def A001414 (n : ℕ) : ℕ := (Nat.primeFactorsList n).sum

/-- The Mobius transform of f: n -> Sum_{d | n} mu(n/d) * f(d). -/
def moebiusTransform (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * f d

/-- A140508: the Mobius transform applied twice to A001414. -/
def a (n : ℕ) : ℤ := moebiusTransform (moebiusTransform (fun k => (A001414 k : ℤ))) n

end Problem


