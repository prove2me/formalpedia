-- Prove2me | Definitions.hex_34.hex_7e.Def_UniformMordellCount_Statement
-- name    : UniformMordellCount_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:46.451699+00:00
-- url     : https://prove2.me/theorems/347e2a02-836f-528e-9b59-1f83bc01dc27
-- title:
--   Uniform Mordell count statement
-- statement:
--   Asserts the uniform bound on points of smooth curves using the explicit degree bound function.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:70

import Mathlib
import Definitions.hex_f7.hex_16.Def_UniformMordellCount_Arithmetic_CurveBounds_degreeBound_v2
import Definitions.hex_f1.hex_e2.Def_UniformMordellCount_Arithmetic_SmoothCurve_UniformPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount

def Statement : Prop :=
  Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound


