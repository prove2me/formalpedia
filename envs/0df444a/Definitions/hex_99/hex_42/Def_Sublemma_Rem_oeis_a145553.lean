-- Prove2me | Definitions.hex_99.hex_42.Def_Sublemma_Rem_oeis_a145553
-- name    : Sublemma_Rem_oeis_a145553
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:40.267774+00:00
-- url     : https://prove2.me/theorems/9942c2d4-389e-59ce-a049-1a7c9f2c63df
-- title:
--   Helpers for oeis:a145553
-- statement:
--   Lean definitions for A145553: Numbers n such that n^2 can be expressed as the sum of 2 positive cubes in exactly 2 different ways..
--
--   Source: https://oeis.org/A145553
-- source:
--   https://oeis.org/A145553

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The number of ways to write m as x^3 + y^3 with 1 <= x <= y. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun t => t.1 ≤ t.2 ∧ t.1 ^ 3 + t.2 ^ 3 = m)).card

end Problem


