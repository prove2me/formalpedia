-- Prove2me | Definitions.hex_44.hex_c0.Def_Sublemma_Rem_oeis_a064796
-- name    : Sublemma_Rem_oeis_a064796
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:19.445039+00:00
-- url     : https://prove2.me/theorems/44c0f850-72c9-5cfb-b2c2-01ea4d8ad103
-- title:
--   Helpers for oeis:a064796
-- statement:
--   Lean definitions for OEIS A064796: the min-max of adjacent products around a circular permutation.
--
--   Source: https://oeis.org/A064796
-- source:
--   https://oeis.org/A064796

import Mathlib

set_option autoImplicit false

namespace Problem

/-- McCranie's conjectured closed form. -/
def f (n : ℕ) : ℕ := if n % 2 = 1 then (n + 1) * (n + 3) / 4 else n * (n + 4) / 4

end Problem


