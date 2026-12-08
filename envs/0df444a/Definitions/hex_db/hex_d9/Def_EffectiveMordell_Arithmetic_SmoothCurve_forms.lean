-- Prove2me | Definitions.hex_db.hex_d9.Def_EffectiveMordell_Arithmetic_SmoothCurve_forms
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_forms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:57.748419+00:00
-- url     : https://prove2.me/theorems/dbd910d0-c703-5036-bff1-b10245681a12
-- title:
--   Regular differential forms on a smooth curve
-- statement:
--   The $F$-submodule of differentials of the function field that are regular at every point of the curve.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:89

import Mathlib
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_6f.hex_46.Def_EffectiveMordell_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Common.Arithmetic.SmoothCurve.formsOn F (Common.Arithmetic.SmoothCurve.localRing x)


