-- Prove2me | Definitions.hex_e0.hex_5b.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_instCharZeroSubtypeFracFieldMemIntermediateFieldFunctionField
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_instCharZeroSubtypeFracFieldMemIntermediateFieldFunctionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:16.511625+00:00
-- url     : https://prove2.me/theorems/e05b910d-cc58-5a4d-b06c-c362a519448e
-- title:
--   Function field has characteristic zero
-- statement:
--   Instance showing the function field of a projective variety has characteristic zero when the base field does.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:59

import Mathlib
import Definitions.hex_f0.hex_46.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
namespace ProjVariety
variable {k : Type} [Field k] (V : ProjVariety k)

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective


