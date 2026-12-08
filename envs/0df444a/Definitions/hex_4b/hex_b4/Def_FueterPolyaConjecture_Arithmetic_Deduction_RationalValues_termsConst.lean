-- Prove2me | Definitions.hex_4b.hex_b4.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_termsConst
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_termsConst
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:15:15.820296+00:00
-- url     : https://prove2.me/theorems/4bb4594f-acae-5ff0-b666-9fc522d9506e
-- title:
--   Number of terms constant
-- statement:
--   The natural number obtained by applying the sum of two bounds to the explicit subspace constant.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:263

import Mathlib
import Definitions.hex_aa.hex_ce.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_subspaceConstant
import Definitions.hex_e6.hex_01.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_sumOfTwoBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Deduction.RationalValues

def termsConst : ℕ := sumOfTwoBounds subspaceConstant


