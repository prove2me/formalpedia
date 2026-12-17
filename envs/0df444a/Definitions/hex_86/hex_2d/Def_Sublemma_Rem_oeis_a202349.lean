-- Prove2me | Definitions.hex_86.hex_2d.Def_Sublemma_Rem_oeis_a202349
-- name    : Sublemma_Rem_oeis_a202349
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.092537+00:00
-- url     : https://prove2.me/theorems/862d786b-bd55-58d6-8769-034b5af2d662
-- title:
--   Helpers for oeis:a202349
-- statement:
--   Lean definitions for A202349: Lexicographically earliest sequence such that the sequence and its first and second.
--
--   Source: https://oeis.org/A202349
-- source:
--   https://oeis.org/A202349

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The sequence with first terms 1, 3, 9 whose third differences equal itself. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | n + 3 => 3 * a (n + 2) - 3 * a (n + 1) + 2 * a n

/-- First differences. -/
def d1 (n : ℕ) : ℤ := a (n + 1) - a n

/-- Second differences. -/
def d2 (n : ℕ) : ℤ := d1 (n + 1) - d1 n

/-- Third differences. -/
def d3 (n : ℕ) : ℤ := d2 (n + 1) - d2 n

end Problem


