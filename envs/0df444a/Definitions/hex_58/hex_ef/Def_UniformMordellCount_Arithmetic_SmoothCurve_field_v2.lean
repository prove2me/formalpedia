-- Prove2me | Definitions.hex_58.hex_ef.Def_UniformMordellCount_Arithmetic_SmoothCurve_field_v2
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_field_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:38.753706+00:00
-- url     : https://prove2.me/theorems/58efacb2-1a72-5d5c-9908-877f1913e9ef
-- title:
--   Function field of a smooth curve
-- statement:
--   The function field of the underlying scheme of a smooth curve.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:50

import Mathlib
import Definitions.hex_a1.hex_c0.Def_UniformMordellCount_Arithmetic_SmoothCurve_instIsIntegralX

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

abbrev field : Type := C.X.functionField


