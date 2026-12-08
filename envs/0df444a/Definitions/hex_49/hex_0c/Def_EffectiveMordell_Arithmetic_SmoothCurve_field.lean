-- Prove2me | Definitions.hex_49.hex_0c.Def_EffectiveMordell_Arithmetic_SmoothCurve_field
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_field
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:42.699482+00:00
-- url     : https://prove2.me/theorems/490c43da-d5da-5d3e-a252-cd92aef62d59
-- title:
--   Function field of a smooth curve
-- statement:
--   The function field of the underlying scheme of a smooth curve.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:85

import Mathlib
import Definitions.hex_1f.hex_62.Def_EffectiveMordell_Arithmetic_SmoothCurve_instIsIntegralX

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

abbrev field : Type := C.X.functionField


