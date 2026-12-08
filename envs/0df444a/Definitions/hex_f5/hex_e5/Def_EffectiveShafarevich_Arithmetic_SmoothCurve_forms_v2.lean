-- Prove2me | Definitions.hex_f5.hex_e5.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_forms_v2
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_forms_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:13.421478+00:00
-- url     : https://prove2.me/theorems/f5e5aa13-b7e2-5480-831d-34b4c5b3c22d
-- title:
--   Regular differential forms on a smooth curve
-- statement:
--   The $F$-submodule of differentials of the function field that are regular at every point of the curve.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:71

import Mathlib
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_b5.hex_6b.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Common.Arithmetic.SmoothCurve.formsOn F (Common.Arithmetic.SmoothCurve.localRing x)


