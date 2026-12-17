-- Prove2me | Definitions.hex_2a.hex_98.Def_Sublemma_Rem_mo_513625
-- name    : Sublemma_Rem_mo_513625
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:13.074475+00:00
-- url     : https://prove2.me/theorems/2a9844c0-3f6d-50a3-ab13-00e9305dff13
-- title:
--   Helpers for mo:513625
-- statement:
--   Lean definitions for Cousin primes cannot take these forms.
--
--   Source: https://mathoverflow.net/questions/513625
-- source:
--   https://mathoverflow.net/questions/513625

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `n` is of one of the four forms `12xy ∓ 2x ∓ 2y ± 1` from the question, with `x, y ≥ 1`. -/
def IsForm (n : ℕ) : Prop :=
  ∃ x y : ℤ, 1 ≤ x ∧ 1 ≤ y ∧
    ((n : ℤ) = 12 * x * y - 2 * x - 2 * y + 1 ∨ (n : ℤ) = 12 * x * y + 2 * x + 2 * y + 1 ∨
      (n : ℤ) = 12 * x * y + 2 * x - 2 * y - 1 ∨ (n : ℤ) = 12 * x * y - 2 * x + 2 * y - 1)

end Problem


