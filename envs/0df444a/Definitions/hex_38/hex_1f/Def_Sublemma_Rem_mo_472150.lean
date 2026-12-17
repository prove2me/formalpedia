-- Prove2me | Definitions.hex_38.hex_1f.Def_Sublemma_Rem_mo_472150
-- name    : Sublemma_Rem_mo_472150
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:29.109487+00:00
-- url     : https://prove2.me/theorems/381ff53f-c117-551e-bca8-401893f56908
-- title:
--   Helpers for mo:472150
-- statement:
--   Lean definitions for Divisor sums of the Jordan totient function.
--
--   Source: https://mathoverflow.net/questions/472150
-- source:
--   https://mathoverflow.net/questions/472150

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The Jordan totient function by its product formula. -/
def jordan (k n : ℕ) : ℚ :=
  (n : ℚ) ^ k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ k)

end Problem


