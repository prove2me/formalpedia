-- Prove2me | Definitions.hex_f0.hex_7a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_field
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_field
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:35.037573+00:00
-- url     : https://prove2.me/theorems/f07a3474-1d38-50ee-b31a-920c540215d6
-- title:
--   Function field of a smooth curve
-- statement:
--   The function field of the underlying scheme of a smooth curve.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:264

import Mathlib
import Definitions.hex_8d.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instIsIntegralX

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

abbrev field : Type := C.X.functionField


