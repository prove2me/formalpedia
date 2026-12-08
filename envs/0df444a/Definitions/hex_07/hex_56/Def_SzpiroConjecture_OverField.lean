-- Prove2me | Definitions.hex_07.hex_56.Def_SzpiroConjecture_OverField
-- name    : SzpiroConjecture_OverField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:21.3669+00:00
-- url     : https://prove2.me/theorems/07566d1b-426b-59a4-a9ec-6247c2055f35
-- title:
--   Szpiro inequality over number fields (explicit constants)
-- statement:
--   The sharp Szpiro inequality over number fields with a specific explicit constant function built from the tower constant.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:175

import Mathlib
import Definitions.hex_e6.hex_17.Def_Common_Corollaries_SzpiroFieldSharpWith
import Definitions.hex_f9.hex_e0.Def_SzpiroConjecture_Arithmetic_ExplicitConstantsForm_sharpConstant_v2
import Definitions.hex_86.hex_65.Def_SzpiroConjecture_Corollaries_szpiroFieldSharpConst_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture

def OverField : Prop :=
  Common.Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)


