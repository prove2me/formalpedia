-- Prove2me | Definitions.hex_f0.hex_10.Def_Common_Arithmetic_Deduction_BinaryValues_evaluation
-- name    : Common_Arithmetic_Deduction_BinaryValues_evaluation
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:49.720359+00:00
-- url     : https://prove2.me/theorems/f010d7a9-66fb-517b-9bfe-7746b5cbfccc
-- title:
--   Evaluate a binary polynomial at rational points
-- statement:
--   The value of a two-variable rational polynomial at a pair of rationals.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:17 (identical copy shared by FueterPolyaConjecture.lean, PolynomialValues.lean)

import Mathlib
import Definitions.hex_b8.hex_0c.Def_Common_Arithmetic_Deduction_BinaryValues_BinaryPolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace Common
noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f


