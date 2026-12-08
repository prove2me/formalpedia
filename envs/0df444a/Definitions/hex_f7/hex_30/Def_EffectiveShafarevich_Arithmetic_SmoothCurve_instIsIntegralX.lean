-- Prove2me | Definitions.hex_f7.hex_30.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_instIsIntegralX
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_instIsIntegralX
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:47.12825+00:00
-- url     : https://prove2.me/theorems/f730cac8-575f-5482-ad75-4f00ab3d7ee8
-- title:
--   Smooth curve is an integral scheme
-- statement:
--   Instance showing the underlying scheme of a smooth curve is integral, deduced from geometric integrality.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:65

import Mathlib
import Definitions.hex_6f.hex_88.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom


