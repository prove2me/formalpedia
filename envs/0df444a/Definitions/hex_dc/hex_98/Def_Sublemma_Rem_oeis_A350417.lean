-- Prove2me | Definitions.hex_dc.hex_98.Def_Sublemma_Rem_oeis_A350417
-- name    : Sublemma_Rem_oeis_A350417
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:28.946324+00:00
-- url     : https://prove2.me/theorems/dc985b5c-aa26-578b-ba24-b7a752183f49
-- title:
--   Helpers for oeis:A350417
-- statement:
--   Lean definitions for OEIS A350417.
--
--   Source: https://oeis.org/A350417
-- source:
--   https://oeis.org/A350417

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The listed initial values of the maximum row count for squares of sizes up to `n`. -/
def a (n : ℕ) : ℕ :=
  [0, 1, 2, 4, 5, 7, 8, 12, 12, 16, 15, 20, 24, 26, 25, 30, 29, 35, 33, 40,
   40, 47, 46, 61, 51, 73, 56, 63, 61, 71, 71, 82, 82, 90, 83, 96, 95, 108,
   99, 108, 111, 127, 102, 146, 144, 130, 150, 150, 161, 144, 160, 175, 173,
   186, 162, 183, 179, 200, 182, 202, 197, 226][n]!

end Problem


