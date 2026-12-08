-- Prove2me | Definitions.hex_8d.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instIsIntegralX
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_instIsIntegralX
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.018037+00:00
-- url     : https://prove2.me/theorems/8d15a207-3bc0-5031-be9f-ba5140695fa9
-- title:
--   Smooth curve is an integral scheme
-- statement:
--   Instance showing the underlying scheme of a smooth curve is integral, deduced from geometric integrality.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:262

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom


