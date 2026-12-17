-- Prove2me | Definitions.hex_6b.hex_15.Def_Sublemma_Rem_oeis_a367175
-- name    : Sublemma_Rem_oeis_a367175
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:11.632804+00:00
-- url     : https://prove2.me/theorems/6b15b794-e3e5-5131-a2d5-5de124110d49
-- title:
--   Helpers for oeis:a367175
-- statement:
--   Lean definitions for A367175: a(n) = Sum_{d | n} (-1)^[d is prime] * d divides sigma(n) only for seven n.
--
--   Source: https://oeis.org/A367175
-- source:
--   https://oeis.org/A367175

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A367175: the sum of the divisors of `n`, with prime divisors counted negatively. -/
def a (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, if Nat.Prime d then -(d : ℤ) else (d : ℤ)

end Problem


