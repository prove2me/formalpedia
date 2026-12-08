-- Prove2me | Definitions.hex_b9.hex_0d.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeTwoWith_v2
-- name    : AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeTwoWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:03.274488+00:00
-- url     : https://prove2.me/theorems/b90d74ca-c05c-5209-a235-3897f0ad74b6
-- title:
--   Abc inequality with slope near two
-- statement:
--   Asserts the constant slope inequality with both slopes equal to $2 + 1/(t+1)$ for every $t$, using a given constant function and exponent.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:46

import Mathlib
import Definitions.hex_55.hex_9a.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_AllFieldsAt_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.ConstantSlope
open NumberField Module

def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E


