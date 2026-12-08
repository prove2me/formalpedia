-- Prove2me | Definitions.hex_3d.hex_43.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_field_v2
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_field_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:38.637222+00:00
-- url     : https://prove2.me/theorems/3d43f104-b3f9-5423-8e49-001dd78469ed
-- title:
--   Function field of a smooth curve
-- statement:
--   The function field of the underlying scheme of a smooth curve.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:67

import Mathlib
import Definitions.hex_f7.hex_30.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_instIsIntegralX

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

abbrev field : Type := C.X.functionField


