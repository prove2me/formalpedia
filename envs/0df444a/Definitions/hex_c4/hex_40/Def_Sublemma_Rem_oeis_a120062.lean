-- Prove2me | Definitions.hex_c4.hex_40.Def_Sublemma_Rem_oeis_a120062
-- name    : Sublemma_Rem_oeis_a120062
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:32.729159+00:00
-- url     : https://prove2.me/theorems/c4409b4d-77a9-590f-b63a-293a311ac05e
-- title:
--   Helpers for oeis:a120062
-- statement:
--   Lean definitions for A120062: Number of triangles with integer sides a <= b <= c having integer inradius n..
--
--   Source: https://oeis.org/A120062
-- source:
--   https://oeis.org/A120062

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `a ≤ b ≤ c` are the sides of a nondegenerate triangle with inradius `r`. -/
def HasInradius (r a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
    ((b : ℤ) + c - a) * ((a : ℤ) + c - b) * ((a : ℤ) + b - c) = 4 * (r : ℤ) ^ 2 * ((a : ℤ) + b + c)

end Problem


