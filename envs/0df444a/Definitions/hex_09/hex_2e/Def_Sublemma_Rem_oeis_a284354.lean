-- Prove2me | Definitions.hex_09.hex_2e.Def_Sublemma_Rem_oeis_a284354
-- name    : Sublemma_Rem_oeis_a284354
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:34.060486+00:00
-- url     : https://prove2.me/theorems/092ee3c8-f1ac-55cf-97f6-f7f86defb480
-- title:
--   Helpers for oeis:a284354
-- statement:
--   Lean definitions for OEIS A284354: Barker's conjectures for the x-axis of the two-dimensional Rule 899.
--
--   Source: https://oeis.org/A284354 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A284354 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- Stage t of the two-dimensional Rule 899 from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => Nat.testBit 899 ((state t x y).toNat + 2 * ((state t (x - 1) y).toNat +
      (state t (x + 1) y).toNat + (state t x (y - 1)).toNat + (state t x (y + 1)).toNat))

/-- A284354(n): the cells (0,0), ..., (n,0) of stage n as a binary number, origin first. -/
def a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), if state n (j : ℤ) 0 then 2 ^ (n - j) else 0

end Problem


