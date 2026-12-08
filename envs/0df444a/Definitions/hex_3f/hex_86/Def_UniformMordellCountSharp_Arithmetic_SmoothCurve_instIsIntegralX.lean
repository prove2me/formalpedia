-- Prove2me | Definitions.hex_3f.hex_86.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_instIsIntegralX
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_instIsIntegralX
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:50.950187+00:00
-- url     : https://prove2.me/theorems/3f862843-dfe4-54ad-b29f-2ed5aa7c35ef
-- title:
--   Smooth curve is an integral scheme
-- statement:
--   Instance showing the underlying scheme of a smooth curve is integral, deduced from geometric integrality.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:76

import Mathlib
import Definitions.hex_90.hex_3b.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom


