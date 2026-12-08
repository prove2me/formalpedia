-- Prove2me | Definitions.hex_0b.hex_56.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_forms
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_forms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:33.898463+00:00
-- url     : https://prove2.me/theorems/0b56ee71-bb28-5983-8589-8c25917ed424
-- title:
--   Regular differential forms on a smooth curve
-- statement:
--   The $F$-submodule of differentials of the function field that are regular at every point of the curve.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:82

import Mathlib
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_80.hex_fe.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Common.Arithmetic.SmoothCurve.formsOn F (Common.Arithmetic.SmoothCurve.localRing x)


