-- Prove2me | Definitions.hex_a5.hex_5f.Def_UniformBombieriLang_Statement_v2
-- name    : UniformBombieriLang_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:20.364785+00:00
-- url     : https://prove2.me/theorems/a55ff5e2-0fcf-5398-82fa-323c2dd20ba9
-- title:
--   Uniform Bombieri-Lang statement
-- statement:
--   The conjunction of the uniform polynomial, uniform Lang and uniform point count properties.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:99

import Mathlib
import Definitions.hex_10.hex_76.Def_UniformBombieriLang_UniformPoints_PointBounds_Count_v2
import Definitions.hex_d5.hex_9a.Def_UniformBombieriLang_UniformPoints_PointBounds_Lang_v2
import Definitions.hex_b6.hex_7f.Def_UniformBombieriLang_UniformPoints_PointBounds_Uniform_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧ UniformPoints.PointBounds.Count


