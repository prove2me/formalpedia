-- Prove2me | Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients
-- name    : EH_SiegelCoefficients
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:18:21.790482+00:00
-- url     : https://prove2.me/theorems/777e9711-7f71-544f-8196-0ef9524e833d
-- title:
--   Coefficients of ζ·L(χ₁)·L(χ₂)·L(χ₃)
-- statement:
--   For Dirichlet characters $\chi_1, \chi_2, \chi_3$ defines the arithmetic function
--   $$a = (1 * \chi_1) * (\chi_2 * \chi_3)$$
--   (`fourCoeff`), whose Dirichlet series is $\zeta(s)L(s,\chi_1)L(s,\chi_2)L(s,\chi_3)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelCoefficients.lean

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

/-- The coefficients of `ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₃)`. -/
noncomputable def fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : ArithmeticFunction ℂ :=
  zetaMul χ1 * (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·))

end ElliottHalberstam


