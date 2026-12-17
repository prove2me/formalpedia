-- Prove2me | Definitions.hex_28.hex_59.Def_Sublemma_Rem_oeis_a266610
-- name    : Sublemma_Rem_oeis_a266610
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:03.068581+00:00
-- url     : https://prove2.me/theorems/2859ebdb-9658-59bf-a7de-eb5ccf47da12
-- title:
--   Helpers for oeis:a266610
-- statement:
--   Lean definitions for OEIS A266610: Barker's recurrence and g.f. and Keller's closed forms for Rule 41.
--
--   Source: https://oeis.org/A266610 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A266610 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- One step of an elementary cellular automaton in Wolfram's numbering. -/
def step (rule : ℕ) (s : ℤ → Bool) (x : ℤ) : Bool :=
  Nat.testBit rule (4 * (s (x - 1)).toNat + 2 * (s x).toNat + (s (x + 1)).toNat)

/-- The automaton started from a single ON cell at 0. -/
def state (rule : ℕ) : ℕ → ℤ → Bool
  | 0 => fun x => decide (x = 0)
  | n + 1 => step rule (state rule n)

/-- Row n (cells -n..n) read as a binary number, leftmost cell most significant. -/
def rowValue (s : ℤ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * n + 1), (s ((n : ℤ) - i)).toNat * 2 ^ i

/-- A266610(n). -/
def a (n : ℕ) : ℕ := rowValue (state 41 n) n

/-- The generating function Sum_{n >= 0} a(n) x^n. -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

end Problem


