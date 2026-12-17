-- Prove2me | Definitions.hex_fd.hex_b0.Def_Sublemma_Rem_oeis_a195236
-- name    : Sublemma_Rem_oeis_a195236
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:41.45248+00:00
-- url     : https://prove2.me/theorems/fdb0360a-66ce-51ce-9168-6141a174c0c4
-- title:
--   Helpers for oeis:a195236
-- statement:
--   Lean definitions for A195236: Number of lower triangles of a 6 X 6 0..n array with each element differing from all of its diagonal, vertic....
--
--   Source: https://oeis.org/A195236
-- source:
--   https://oeis.org/A195236

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A cell of the lower triangle of a 6 X 6 array: the cell in row `p.1` and column `p.2`,
with `p.2 ≤ p.1`. -/
abbrev Cell := {p : Fin 6 × Fin 6 // p.2 ≤ p.1}

/-- Two cells are diagonal, vertical, antidiagonal or horizontal neighbors: they are distinct and
their rows, and their columns, differ by at most 1. -/
def Adj (p q : Fin 6 × Fin 6) : Prop :=
  p ≠ q ∧ |(p.1 : ℤ) - q.1| ≤ 1 ∧ |(p.2 : ℤ) - q.2| ≤ 1

/-- Each element of the lower triangle `f` differs from all of its neighbors by one or less. -/
def Good {n : ℕ} (f : Cell → Fin (n + 1)) : Prop :=
  ∀ p q : Cell, Adj p.1 q.1 → |(f p : ℤ) - f q| ≤ 1

/-- A195236(n): the number of lower triangles of a 6 X 6 array with entries in 0..n in which each
element differs from all of its neighbors by one or less. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Cell → Fin (n + 1) // Good f}

end Problem


