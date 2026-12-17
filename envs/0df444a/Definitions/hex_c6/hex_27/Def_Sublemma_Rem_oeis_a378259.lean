-- Prove2me | Definitions.hex_c6.hex_27.Def_Sublemma_Rem_oeis_a378259
-- name    : Sublemma_Rem_oeis_a378259
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:24:44.875482+00:00
-- url     : https://prove2.me/theorems/c6276cdb-ecd6-58aa-913b-92cd5ccf9003
-- title:
--   Helpers for oeis:a378259
-- statement:
--   Lean definitions for OEIS A378259.
--
--   Source: https://oeis.org/A378259
-- source:
--   https://oeis.org/A378259

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- The source's ratio `A(X²)/A(X)` evaluated at `4X` and divided by `4`. -/
noncomputable def scaledRatio (B : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ d ∈ n.divisors, (4 : ℤ) ^ (n - d) * ArithmeticFunction.moebius (n / d) * coeff d B

/-- The source series `A(16X²)/16`, with coefficient `4^(d−1) * a(d)` at `2d`. -/
noncomputable def scaledSquareSubstitution (B : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if 0 < n ∧ 2 ∣ n then (4 : ℤ) ^ (n / 2 - 1) * coeff (n / 2) B else 0

/-- Indices that are one more than a power of two. -/
def specialIndex (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k + 1

end Problem


