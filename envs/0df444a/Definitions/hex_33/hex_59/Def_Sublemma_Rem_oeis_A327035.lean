-- Prove2me | Definitions.hex_33.hex_59.Def_Sublemma_Rem_oeis_A327035
-- name    : Sublemma_Rem_oeis_A327035
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:22.605487+00:00
-- url     : https://prove2.me/theorems/335992e9-85b6-55d2-9e8d-25d7f52f3c98
-- title:
--   Helpers for oeis:A327035
-- statement:
--   Lean definitions for OEIS A327035.
--
--   Source: https://oeis.org/A327035
-- source:
--   https://oeis.org/A327035

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The terms begin with the listed prefix and then repeat the Fibonacci
recurrence used by the displayed pattern. -/
def a (n : ℕ) : ℕ :=
  if n < 3 then
    [1, 1, 0][n]!
  else if n % 3 = 0 then
    Nat.fib (n / 3 + 1)
  else if n % 3 = 1 then
    Nat.fib (n / 3 + 1)
  else
    Nat.fib (n / 3)

end Problem


