-- Prove2me | Definitions.hex_8b.hex_b3.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeOneWith_v2
-- name    : AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeOneWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:49.091504+00:00
-- url     : https://prove2.me/theorems/8bb3237b-23ae-523b-bed1-cde80525e20a
-- title:
--   Abc inequality with slope near one
-- statement:
--   Asserts the constant slope inequality with radical slope $1 + 1/(t+1)$ for every $t$, using given functions for the other constants.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:48

import Mathlib
import Definitions.hex_55.hex_9a.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_AllFieldsAt_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.ConstantSlope
open NumberField Module

def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)


