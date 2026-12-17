-- Prove2me | Definitions.hex_a8.hex_42.Def_Sublemma_Rem_oeis_A396354
-- name    : Sublemma_Rem_oeis_A396354
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:57:41.561681+00:00
-- url     : https://prove2.me/theorems/a8421005-de26-5fd6-b953-4487254549dc
-- title:
--   Helpers for oeis:A396354
-- statement:
--   Lean definitions for OEIS A396354.
--
--   Source: https://oeis.org/A396354
-- source:
--   https://oeis.org/A396354

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The conjectured number of unsatisfiable 4-clause 3-SAT formulas. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
    2818 * n ^ 2 - 10011 * n + 6789) / 18

end Problem


