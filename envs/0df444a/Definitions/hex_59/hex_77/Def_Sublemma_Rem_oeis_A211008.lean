-- Prove2me | Definitions.hex_59.hex_77.Def_Sublemma_Rem_oeis_A211008
-- name    : Sublemma_Rem_oeis_A211008
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:06.759612+00:00
-- url     : https://prove2.me/theorems/59778a1f-a2cc-551f-b101-ef2a044ebce9
-- title:
--   Helpers for oeis:A211008
-- statement:
--   Lean definitions for OEIS A211008.
--
--   Source: https://oeis.org/A211008
-- source:
--   https://oeis.org/A211008

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Number of rectangles of area 2 at stage `n`, indexed from the OEIS offset. -/
def a (n : ℕ) : ℕ :=
  [0, 0, 0, 2, 0, 4, 0, 4, 4, 4, 8, 8, 2, 8, 12, 4, 8, 12, 4, 12, 12, 4, 16, 16,
    4, 16, 20, 4, 20, 20, 4, 32, 28, 4, 40, 44, 8, 2, 40, 52, 12, 4, 40, 52, 12,
    4, 44, 52, 12, 4, 48, 56, 12, 4, 48, 60, 12, 4, 52, 60, 12, 4, 64, 68, 12,
    4, 72, 84, 16, 4].getD n 0

end Problem


