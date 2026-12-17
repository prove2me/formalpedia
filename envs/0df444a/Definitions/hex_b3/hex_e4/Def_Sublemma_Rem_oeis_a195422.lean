-- Prove2me | Definitions.hex_b3.hex_e4.Def_Sublemma_Rem_oeis_a195422
-- name    : Sublemma_Rem_oeis_a195422
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:42.136849+00:00
-- url     : https://prove2.me/theorems/b3e4f4ef-9294-5119-a113-034ef3b59617
-- title:
--   Helpers for oeis:a195422
-- statement:
--   Lean definitions for Two recurrences for OEIS A195422.
--
--   Source: https://oeis.org/A195422
-- source:
--   https://oeis.org/A195422

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A195422. -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (-2 : ℚ) ^ k * (2 * (n : ℚ)) * ((2 * n - k).choose k : ℚ) * ((n - k).factorial : ℚ) /
      ((2 * n - k : ℕ) : ℚ)

end Problem


