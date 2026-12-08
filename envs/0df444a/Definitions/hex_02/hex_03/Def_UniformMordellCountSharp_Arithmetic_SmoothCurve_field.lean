-- Prove2me | Definitions.hex_02.hex_03.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_field
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_field
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:44.476663+00:00
-- url     : https://prove2.me/theorems/02031349-4aa2-591e-af22-5dd3b00541c3
-- title:
--   Function field of a smooth curve
-- statement:
--   The function field of the underlying scheme of a smooth curve.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:78

import Mathlib
import Definitions.hex_3f.hex_86.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_instIsIntegralX

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

abbrev field : Type := C.X.functionField


