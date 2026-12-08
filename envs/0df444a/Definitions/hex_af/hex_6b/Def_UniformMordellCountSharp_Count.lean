-- Prove2me | Definitions.hex_af.hex_6b.Def_UniformMordellCountSharp_Count
-- name    : UniformMordellCountSharp_Count
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:21.504945+00:00
-- url     : https://prove2.me/theorems/af6b1eec-78ba-5199-929f-f8ce38213a8e
-- title:
--   Sharp uniform Mordell count
-- statement:
--   Asserts the uniform bound on points of smooth curves with a specific Ackermann-type bound.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:107

import Mathlib
import Definitions.hex_31.hex_4f.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_UniformPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp

def Count : Prop :=
  Arithmetic.SmoothCurve.UniformPoints fun b => ack 11 (b + 5)


