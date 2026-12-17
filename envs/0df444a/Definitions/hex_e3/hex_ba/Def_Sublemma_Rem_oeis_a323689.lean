-- Prove2me | Definitions.hex_e3.hex_ba.Def_Sublemma_Rem_oeis_a323689
-- name    : Sublemma_Rem_oeis_a323689
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:35.77292+00:00
-- url     : https://prove2.me/theorems/e3ba5f4f-5fdc-56d2-816a-761210ed37a5
-- title:
--   Helpers for oeis:a323689
-- statement:
--   Lean definitions for A323689: G.f.: Sum_{n>=0} (x^n + i)^n / (1 + i*x^n)^(n+1), in which the constant term is taken to be 1..
--
--   Source: https://oeis.org/A323689
-- source:
--   https://oeis.org/A323689

import Mathlib

set_option autoImplicit false

namespace Problem

open PowerSeries

/-- The imaginary unit `i` of the Gaussian integers. -/
def gi : GaussianInt := ⟨0, 1⟩

/-- The `n`-th summand `(x^n + i)^n / (1 + i*x^n)^(n+1)` of the g.f., in `GaussianInt⟦x⟧`
(used for `n ≥ 1`). -/
noncomputable def summand (n : ℕ) : PowerSeries GaussianInt :=
  (X ^ n + C gi) ^ n * Ring.inverse ((1 + C gi * X ^ n) ^ (n + 1))

/-- A323689: `a 0 = 1` (the constant term is taken to be 1), and for `m ≥ 1`, `a m` is the
(real part of the) coefficient of `x^m` in the g.f., to which only the summands
`1 ≤ n ≤ m` contribute. -/
noncomputable def a (m : ℕ) : ℤ :=
  if m = 0 then 1 else (coeff m (∑ n ∈ Finset.Icc 1 m, summand n)).re

end Problem


