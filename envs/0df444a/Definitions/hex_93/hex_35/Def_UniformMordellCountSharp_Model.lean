-- Prove2me | Definitions.hex_93.hex_35.Def_UniformMordellCountSharp_Model
-- name    : UniformMordellCountSharp_Model
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:38.224136+00:00
-- url     : https://prove2.me/theorems/93355b6d-6445-554b-b7ad-2a63d51418e1
-- title:
--   Sharp uniform Mordell model
-- statement:
--   Asserts the uniform model property for smooth curves with the strong bound function.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:110

import Mathlib
import Definitions.hex_db.hex_29.Def_UniformMordellCountSharp_Arithmetic_CurveBounds_strongBound
import Definitions.hex_13.hex_80.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_UniformModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp

def Model : Prop :=
  Arithmetic.SmoothCurve.UniformModel Arithmetic.CurveBounds.strongBound


