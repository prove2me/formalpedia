-- Prove2me | Definitions.hex_a0.hex_df.Def_Sublemma_Rem_oeis_a281214
-- name    : Sublemma_Rem_oeis_a281214
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:19.923045+00:00
-- url     : https://prove2.me/theorems/a0dfd0ad-1a07-5583-a845-4ea5d6238517
-- title:
--   Helpers for oeis:a281214
-- statement:
--   Lean definitions for OEIS A281214: Barker's conjectures for the left x-axis of the two-dimensional Rule 342 in binary.
--
--   Source: https://oeis.org/A281214 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A281214 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- Stage t of the two-dimensional Rule 342 from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => Nat.testBit 342 ((state t x y).toNat + 2 * ((state t (x - 1) y).toNat +
      (state t (x + 1) y).toNat + (state t x (y - 1)).toNat + (state t x (y + 1)).toNat))

/-- A281214(n): the cells (-n,0), ..., (0,0) of stage n as decimal digits, left edge first. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if state n (-(k : ℤ)) 0 then 10 ^ k else 0

end Problem


