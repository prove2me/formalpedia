-- Prove2me | Definitions.hex_75.hex_6a.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_instCharZeroSubtypeFracFieldMemIntermediateFieldFunctionField
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_instCharZeroSubtypeFracFieldMemIntermediateFieldFunctionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:20.940674+00:00
-- url     : https://prove2.me/theorems/756aa4c6-7302-56b9-a31e-f275fb594f21
-- title:
--   Function field has characteristic zero
-- statement:
--   Instance showing the function field of a projective variety has characteristic zero when the base field does.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:55

import Mathlib
import Definitions.hex_9c.hex_40.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective


