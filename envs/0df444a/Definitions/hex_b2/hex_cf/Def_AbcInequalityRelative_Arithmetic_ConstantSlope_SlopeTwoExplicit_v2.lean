-- Prove2me | Definitions.hex_b2.hex_cf.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeTwoExplicit_v2
-- name    : AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeTwoExplicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:25.455127+00:00
-- url     : https://prove2.me/theorems/b2cf6dba-794a-5055-8ac3-43c955957920
-- title:
--   Explicit slope two abc inequality
-- statement:
--   The slope near two inequality with specific explicit constants and exponent.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:54

import Mathlib
import Definitions.hex_b9.hex_0d.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeTwoWith_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.ConstantSlope

def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)


