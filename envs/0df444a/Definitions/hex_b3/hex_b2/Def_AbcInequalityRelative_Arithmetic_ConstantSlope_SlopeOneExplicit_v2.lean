-- Prove2me | Definitions.hex_b3.hex_b2.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeOneExplicit_v2
-- name    : AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeOneExplicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:26.031069+00:00
-- url     : https://prove2.me/theorems/b3b27683-13d3-5ab5-b6a4-8ba4f648a484
-- title:
--   Explicit slope one abc inequality
-- statement:
--   The slope near one inequality with specific explicit doubly exponential constants.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:56

import Mathlib
import Definitions.hex_8b.hex_b3.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeOneWith_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.ConstantSlope

def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))


