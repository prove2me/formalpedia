-- Prove2me | Definitions.hex_35.hex_33.Def_Sublemma_Rem_oeis_a257839
-- name    : Sublemma_Rem_oeis_a257839
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:18:58.112179+00:00
-- url     : https://prove2.me/theorems/35336af2-b512-5cfd-bf9f-5d865687f342
-- title:
--   Helpers for oeis:a257839
-- statement:
--   Lean definitions for Sublemma.OEIS.oeis_a257839.
--
--   Source: https://oeis.org/A257839
-- source:
--   https://oeis.org/A257839

import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

namespace Problem

/-- Predicate: `x` is the smallest positive integer in an Erdős–Straus decomposition
`4 / n = 1 / x + 1 / y + 1 / z` with `0 < x < y < z`, written in cleared-denominator form
`4 * x * y * z = n * (y * z + x * z + x * y)`. -/
def HasESWithX (n x : ℕ) : Prop :=
  0 < x ∧ ∃ y z : ℕ, x < y ∧ y < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- OEIS A257839(n): Smallest `x > 0` admitting integers `x < y < z` with
`4 / n = 1 / x + 1 / y + 1 / z`, or `0` if no such solution exists. -/
noncomputable def A257839 (n : ℕ) : ℕ :=
  sInf { x : ℕ | HasESWithX n x }

end Problem


