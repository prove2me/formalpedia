-- Prove2me | Definitions.hex_ce.hex_80.Def_Sublemma_Rem_oeis_a293379
-- name    : Sublemma_Rem_oeis_a293379
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:16.778513+00:00
-- url     : https://prove2.me/theorems/ce80d481-0c7b-5e70-8d2a-d83d5d9331d9
-- title:
--   Helpers for oeis:a293379
-- statement:
--   Lean definitions for OEIS A293379: G.f. exp( Sum_{n>=1} A052886(n) x^n / n ).
--
--   Source: https://oeis.org/A293379
-- source:
--   https://oeis.org/A293379

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `F` is the e.g.f. of A052886: `F(0) = 0` and `F - F^2 = exp(x) - 1`. -/
def IsEgfA052886 (F : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff F = 0 ∧ F - F ^ 2 = PowerSeries.exp ℚ - 1

/-- `A` is `exp( Sum_{n>=1} L(n) x^n / n )` with `L(n) = n! [x^n] F`, in logarithmic-derivative
form. -/
def IsGf (F A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun n => (n.factorial : ℚ) * PowerSeries.coeff n F)

end Problem


