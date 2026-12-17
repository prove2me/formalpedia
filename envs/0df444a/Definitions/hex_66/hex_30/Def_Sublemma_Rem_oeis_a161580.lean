-- Prove2me | Definitions.hex_66.hex_30.Def_Sublemma_Rem_oeis_a161580
-- name    : Sublemma_Rem_oeis_a161580
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:38.431882+00:00
-- url     : https://prove2.me/theorems/6630cecf-e0a6-5d3b-b0f2-2d65c8ce6fb8
-- title:
--   Helpers for oeis:a161580
-- statement:
--   Lean definitions for A161580: Positions n such that A010060(n) + A010060(n+3) = 1..
--
--   Source: https://oeis.org/A161580
-- source:
--   https://oeis.org/A161580

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A010060: the Thue-Morse sequence, the sum of the binary digits of n, mod 2. -/
def A010060 (n : ℕ) : ℕ := (Nat.digits 2 n).sum % 2

end Problem


