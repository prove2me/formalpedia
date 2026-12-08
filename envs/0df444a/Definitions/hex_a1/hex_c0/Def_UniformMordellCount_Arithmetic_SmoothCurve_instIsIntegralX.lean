-- Prove2me | Definitions.hex_a1.hex_c0.Def_UniformMordellCount_Arithmetic_SmoothCurve_instIsIntegralX
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_instIsIntegralX
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.457547+00:00
-- url     : https://prove2.me/theorems/a1c0a30e-6e70-5c00-8ebf-3a315b52cd74
-- title:
--   Smooth curve is an integral scheme
-- statement:
--   Instance showing the underlying scheme of a smooth curve is integral, deduced from geometric integrality.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:48

import Mathlib
import Definitions.hex_29.hex_38.Def_UniformMordellCount_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom


