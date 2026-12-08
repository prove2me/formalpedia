-- Prove2me | Definitions.hex_45.hex_7b.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_forms
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_forms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:11.464929+00:00
-- url     : https://prove2.me/theorems/457b99f8-4a5f-559d-9a6b-e5da8aafef9f
-- title:
--   Regular differential forms on a smooth curve
-- statement:
--   The $F$-submodule of differentials of the function field that are regular at every point of the curve.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:44

import Mathlib
import Definitions.hex_e8.hex_92.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_instAlgebraField
import Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Common.Arithmetic.SmoothCurve.formsOn F (Common.Arithmetic.SmoothCurve.localRing x)


