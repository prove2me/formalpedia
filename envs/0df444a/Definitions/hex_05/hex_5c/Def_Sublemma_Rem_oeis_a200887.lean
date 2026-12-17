-- Prove2me | Definitions.hex_05.hex_5c.Def_Sublemma_Rem_oeis_a200887
-- name    : Sublemma_Rem_oeis_a200887
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.451971+00:00
-- url     : https://prove2.me/theorems/055cc391-da62-5d4b-939f-f02047f528d8
-- title:
--   Helpers for oeis:a200887
-- statement:
--   Lean definitions for A200887: Number of 0..n arrays x(0..3) of 4 elements without any interior element greater than both neighbors..
--
--   Source: https://oeis.org/A200887
-- source:
--   https://oeis.org/A200887

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The array `x` (positions 0..3, entries in 0..n) has no interior element greater than both
of its neighbors: neither `x 1` is greater than `x 0` and `x 2`, nor `x 2` is greater than
`x 1` and `x 3`. -/
def NoPeak {n : ℕ} (x : Fin 4 → Fin (n + 1)) : Prop :=
  ¬ (x 0 < x 1 ∧ x 2 < x 1) ∧ ¬ (x 1 < x 2 ∧ x 3 < x 2)

instance (n : ℕ) : DecidablePred (@NoPeak n) := fun x =>
  inferInstanceAs (Decidable (¬ (x 0 < x 1 ∧ x 2 < x 1) ∧ ¬ (x 1 < x 2 ∧ x 3 < x 2)))

/-- A200887(n): the number of arrays x(0..3) of 4 elements in 0..n without any interior element
greater than both neighbors. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin 4 → Fin (n + 1) => NoPeak x)).card

end Problem


