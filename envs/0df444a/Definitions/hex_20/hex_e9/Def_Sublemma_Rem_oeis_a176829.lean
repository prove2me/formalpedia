-- Prove2me | Definitions.hex_20.hex_e9.Def_Sublemma_Rem_oeis_a176829
-- name    : Sublemma_Rem_oeis_a176829
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:39.434827+00:00
-- url     : https://prove2.me/theorems/20e9c8d9-f2ec-59af-8e2b-6b25a6d4f058
-- title:
--   Helpers for oeis:a176829
-- statement:
--   Lean definitions for A176829: Quadratic convolution recurrence a(0) = 1, a(1) = 3, a(n+1) = sum a(p)*a(n-p) + n.
--
--   Source: https://oeis.org/A176829
-- source:
--   https://oeis.org/A176829

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Prefix list `[a 0, a 1, ..., a n]` of the sequence A176829. -/
def aList : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1, 3]
  | n + 2 =>
    let prev := aList (n + 1)
    let next := (∑ p ∈ Finset.range (n + 2), prev.getD p 0 * prev.getD (n + 1 - p) 0)
      + ((n : ℤ) + 1)
    prev ++ [next]

/-- The sequence A176829. -/
def a (n : ℕ) : ℤ := (aList n).getD n 0

end Problem


