-- Prove2me | Definitions.hex_21.hex_81.Def_Sublemma_Rem_oeis_a036447
-- name    : Sublemma_Rem_oeis_a036447
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:53.203019+00:00
-- url     : https://prove2.me/theorems/21816291-8eef-514b-90db-1f55d98ded7a
-- title:
--   Helpers for oeis:a036447
-- statement:
--   Lean definitions for OEIS A036447 — double and reverse digits.
--
--   Source: https://oeis.org/A036447
-- source:
--   https://oeis.org/A036447

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Start at 1, then double the previous term and reverse its decimal digits. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.ofDigits 10 (Nat.digits 10 (2 * a n)).reverse

end Problem


