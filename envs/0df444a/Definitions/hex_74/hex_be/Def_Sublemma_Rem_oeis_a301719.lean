-- Prove2me | Definitions.hex_74.hex_be.Def_Sublemma_Rem_oeis_a301719
-- name    : Sublemma_Rem_oeis_a301719
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:57.705824+00:00
-- url     : https://prove2.me/theorems/74be3f9c-e936-51ab-b329-32c735227d9e
-- title:
--   Helpers for oeis:a301719
-- statement:
--   Lean definitions for Quadratic growth of the partial sums in OEIS A301719.
--
--   Source: https://oeis.org/A301719
-- source:
--   https://oeis.org/A301719

import Mathlib

set_option autoImplicit false

namespace Problem

def shell : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 11
  | 3 => 17
  | 4 => 23
  | 5 => 28
  | 6 => 33
  | n + 7 => shell (n + 6) + shell (n + 2) - shell (n + 1)

def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), shell k

end Problem


