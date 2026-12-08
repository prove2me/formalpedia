-- Prove2me | Definitions.hex_9a.hex_bd.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_log
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_log
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:56.351094+00:00
-- url     : https://prove2.me/theorems/9abd3776-c916-5946-bf5e-647376cefc1c
-- title:
--   Logarithm function on a pointed family
-- statement:
--   The function sending a point $y$ to the ratio $c(y)/f(y)$ of the two assignments on a pointed family.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:561

import Mathlib
import Definitions.hex_d4.hex_33.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height
namespace PointedFamily
variable (Φ : PointedFamily)

def log (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y


