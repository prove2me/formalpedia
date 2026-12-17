-- Prove2me | Definitions.hex_1a.hex_37.Def_Sublemma_Rem_oeis_a195234
-- name    : Sublemma_Rem_oeis_a195234
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:43.068595+00:00
-- url     : https://prove2.me/theorems/1a370511-12fa-5700-a73b-612852beb37a
-- title:
--   Helpers for oeis:a195234
-- statement:
--   Lean definitions for A195234: Number of lower triangles of a 4 X 4 0..n array with each element differing from all of its diagonal, vertic....
--
--   Source: https://oeis.org/A195234
-- source:
--   https://oeis.org/A195234

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A cell of the lower triangle of a 4 X 4 array: the cell in row `p.1` and column `p.2`,
with `p.2 ≤ p.1`. -/
abbrev Cell := {p : Fin 4 × Fin 4 // p.2 ≤ p.1}

/-- Two cells are diagonal, vertical, antidiagonal or horizontal neighbors: they are distinct and
their rows, and their columns, differ by at most 1. -/
def Adj (p q : Fin 4 × Fin 4) : Prop :=
  p ≠ q ∧ |(p.1 : ℤ) - q.1| ≤ 1 ∧ |(p.2 : ℤ) - q.2| ≤ 1

/-- Each element of the lower triangle `f` differs from all of its neighbors by one or less. -/
def Good {n : ℕ} (f : Cell → Fin (n + 1)) : Prop :=
  ∀ p q : Cell, Adj p.1 q.1 → |(f p : ℤ) - f q| ≤ 1

/-- A195234(n): the number of lower triangles of a 4 X 4 array with entries in 0..n in which each
element differs from all of its neighbors by one or less. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Cell → Fin (n + 1) // Good f}

end Problem


