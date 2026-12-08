-- Prove2me | Definitions.hex_38.hex_3c.Def_UniformMordellCount_Arithmetic_SmoothCurve_forms_v2
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_forms_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:23.485389+00:00
-- url     : https://prove2.me/theorems/383ce467-78bc-5ddf-9ad0-fb6afd8e21f0
-- title:
--   Regular differential forms on a smooth curve
-- statement:
--   The $F$-submodule of differentials of the function field that are regular at every point of the curve.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:54

import Mathlib
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_0a.hex_13.Def_UniformMordellCount_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Common.Arithmetic.SmoothCurve.formsOn F (Common.Arithmetic.SmoothCurve.localRing x)


