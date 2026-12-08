-- Prove2me | Definitions.hex_22.hex_db.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_forms
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_forms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:33.706921+00:00
-- url     : https://prove2.me/theorems/22dbcd91-7773-51ae-a261-5ffe003b8301
-- title:
--   Regular differential forms on a smooth curve
-- statement:
--   The $F$-submodule of differentials of the function field that are regular at every point of the curve.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:268

import Mathlib
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_ea.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Common.Arithmetic.SmoothCurve.formsOn F (Common.Arithmetic.SmoothCurve.localRing x)


