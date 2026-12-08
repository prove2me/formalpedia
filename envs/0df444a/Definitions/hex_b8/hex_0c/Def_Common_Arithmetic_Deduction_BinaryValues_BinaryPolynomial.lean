-- Prove2me | Definitions.hex_b8.hex_0c.Def_Common_Arithmetic_Deduction_BinaryValues_BinaryPolynomial
-- name    : Common_Arithmetic_Deduction_BinaryValues_BinaryPolynomial
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:27.126479+00:00
-- url     : https://prove2.me/theorems/b80c329e-2f3f-57e8-a093-1372ffb5606d
-- title:
--   Rational polynomials in two variables
-- statement:
--   The type of polynomials in two variables with rational coefficients.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:15 (identical copy shared by FueterPolyaConjecture.lean, PolynomialValues.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ


