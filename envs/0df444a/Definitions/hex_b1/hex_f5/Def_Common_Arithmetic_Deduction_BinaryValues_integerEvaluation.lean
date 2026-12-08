-- Prove2me | Definitions.hex_b1.hex_f5.Def_Common_Arithmetic_Deduction_BinaryValues_integerEvaluation
-- name    : Common_Arithmetic_Deduction_BinaryValues_integerEvaluation
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:20.536947+00:00
-- url     : https://prove2.me/theorems/b1f54bdc-afe9-5fda-a7ea-973dbb1e6544
-- title:
--   Evaluate a binary polynomial at integer points
-- statement:
--   The value of a two-variable rational polynomial at a pair of integers, as a rational number.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:19 (identical copy shared by FueterPolyaConjecture.lean, PolynomialValues.lean)

import Mathlib
import Definitions.hex_f0.hex_10.Def_Common_Arithmetic_Deduction_BinaryValues_evaluation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))


