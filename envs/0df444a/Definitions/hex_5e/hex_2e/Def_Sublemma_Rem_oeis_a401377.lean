-- Prove2me | Definitions.hex_5e.hex_2e.Def_Sublemma_Rem_oeis_a401377
-- name    : Sublemma_Rem_oeis_a401377
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:44.825043+00:00
-- url     : https://prove2.me/theorems/5e2e0c99-0a42-5419-9643-ec0632da7ec9
-- title:
--   Helpers for oeis:a401377
-- statement:
--   Lean definitions for Prime factors of divisor sums for consecutive-prime squares.
--
--   Source: https://oeis.org/A401377
-- source:
--   https://oeis.org/A401377

import Mathlib

set_option autoImplicit false

namespace Problem

open Function
open scoped Classical

def coprimePrimeCount (n : ℕ) : ℕ :=
  (((n.divisors.sum id).primeFactors).filter fun p => ¬ p ∣ n).card

end Problem


