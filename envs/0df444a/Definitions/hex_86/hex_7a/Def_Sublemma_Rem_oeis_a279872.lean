-- Prove2me | Definitions.hex_86.hex_7a.Def_Sublemma_Rem_oeis_a279872
-- name    : Sublemma_Rem_oeis_a279872
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:19.479967+00:00
-- url     : https://prove2.me/theorems/867aff86-d6f6-5d64-8bff-bbe02f9e8968
-- title:
--   Helpers for oeis:a279872
-- statement:
--   Lean definitions for OEIS A279872: Wu's recurrence and g.f. for the x-axis of the 2D Rule 209, in base 2.
--
--   Source: https://oeis.org/A279872 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A279872 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- Rule 209: new state from the cell's state `c` and its number `k` of ON neighbors
(Wolfram's outer totalistic code: bit `2k + c` of 209). -/
def rule (c : Bool) (k : ℕ) : Bool := (209 : ℕ).testBit (2 * k + cond c 1 0)

/-- The four von Neumann neighbors. -/
def nbrs (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]

/-- The automaton on `ℤ × ℤ`, started from the single ON cell at the origin. -/
def state : ℕ → ℤ × ℤ → Bool
  | 0, p => decide (p = (0, 0))
  | t + 1, p => rule (state t p) ((nbrs p).countP (fun q => state t q))

/-- A279872(n): the cells `(-n,0), ..., (0,0)` of stage `n` (left edge first) read as the binary
digits of a number. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if state n ((k : ℤ) - n, 0) then 2 ^ (n - k) else 0

/-- The generating function Sum_{n >= 0} a(n) x^n. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

end Problem


