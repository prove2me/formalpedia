-- Prove2me | Definitions.hex_e6.hex_01.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_sumOfTwoBounds
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_sumOfTwoBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:25.738747+00:00
-- url     : https://prove2.me/theorems/e601f1c4-14a4-56d6-8c48-bb0628afef2d
-- title:
--   Sum of two bounds
-- statement:
--   The sum of a three-argument bound function evaluated at $(2,1,0)$ and at $(3,1,0)$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:261

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Deduction.RationalValues

def sumOfTwoBounds (A : ℕ → ℕ → ℕ → ℕ) : ℕ := A 2 1 0 + A 3 1 0


