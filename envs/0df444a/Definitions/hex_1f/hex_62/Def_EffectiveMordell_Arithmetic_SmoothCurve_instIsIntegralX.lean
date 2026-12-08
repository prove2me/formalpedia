-- Prove2me | Definitions.hex_1f.hex_62.Def_EffectiveMordell_Arithmetic_SmoothCurve_instIsIntegralX
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_instIsIntegralX
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:47.926852+00:00
-- url     : https://prove2.me/theorems/1f628ac5-fe58-531a-b713-0dc49b63b112
-- title:
--   Smooth curve is an integral scheme
-- statement:
--   Instance showing the underlying scheme of a smooth curve is integral, deduced from geometric integrality.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:83

import Mathlib
import Definitions.hex_5b.hex_09.Def_EffectiveMordell_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom


