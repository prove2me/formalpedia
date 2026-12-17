-- Prove2me | Definitions.hex_da.hex_9a.Def_Sublemma_Rem_oeis_a195233
-- name    : Sublemma_Rem_oeis_a195233
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:40.634023+00:00
-- url     : https://prove2.me/theorems/da9a7738-16dc-5f77-8eab-3450becb40dd
-- title:
--   Helpers for oeis:a195233
-- statement:
--   Lean definitions for A195233: Number of lower triangles of a 3 X 3 0..n array with each element differing from all of its diagonal, vertic....
--
--   Source: https://oeis.org/A195233
-- source:
--   https://oeis.org/A195233

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A cell of the lower triangle of a 3 X 3 array: the cell in row `p.1` and column `p.2`,
with `p.2 ≤ p.1`. -/
abbrev Cell := {p : Fin 3 × Fin 3 // p.2 ≤ p.1}

/-- Two cells are diagonal, vertical, antidiagonal or horizontal neighbors: they are distinct and
their rows, and their columns, differ by at most 1. -/
def Adj (p q : Fin 3 × Fin 3) : Prop :=
  p ≠ q ∧ |(p.1 : ℤ) - q.1| ≤ 1 ∧ |(p.2 : ℤ) - q.2| ≤ 1

/-- Each element of the lower triangle `f` differs from all of its neighbors by one or less. -/
def Good {n : ℕ} (f : Cell → Fin (n + 1)) : Prop :=
  ∀ p q : Cell, Adj p.1 q.1 → |(f p : ℤ) - f q| ≤ 1

/-- A195233(n): the number of lower triangles of a 3 X 3 array with entries in 0..n in which each
element differs from all of its neighbors by one or less. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Cell → Fin (n + 1) // Good f}

end Problem


