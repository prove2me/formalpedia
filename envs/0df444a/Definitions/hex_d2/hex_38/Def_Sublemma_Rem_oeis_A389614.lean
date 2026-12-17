-- Prove2me | Definitions.hex_d2.hex_38.Def_Sublemma_Rem_oeis_A389614
-- name    : Sublemma_Rem_oeis_A389614
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:37.873437+00:00
-- url     : https://prove2.me/theorems/d2380161-1a33-593d-bf18-43e8d93a3e07
-- title:
--   Helpers for oeis:A389614
-- statement:
--   Lean definitions for OEIS A389614.
--
--   Source: https://oeis.org/A389614
-- source:
--   https://oeis.org/A389614

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The OEIS formula, with `m = floor(n / 3)`. -/
def a (n : ℕ) : ℕ :=
  2 * n ^ 2 + 1 - ((n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2)

end Problem


