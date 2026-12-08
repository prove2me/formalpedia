-- Prove2me | Definitions.hex_dd.hex_c6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point_centre
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Point_centre
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:46.34448+00:00
-- url     : https://prove2.me/theorems/ddc6094c-1702-59e7-a5b7-aa36815ff4a5
-- title:
--   Centre of a point on a curve
-- statement:
--   The closed point of the curve that a point of a smooth curve sends the closed point of its local ring to.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:274

import Mathlib
import Definitions.hex_a1.hex_57.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def Point.centre {C : SmoothCurve F} (x : C.Point) : C.X := x.1 (IsLocalRing.closedPoint F)


