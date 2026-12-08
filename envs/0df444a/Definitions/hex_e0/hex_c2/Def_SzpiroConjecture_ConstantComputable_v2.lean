-- Prove2me | Definitions.hex_e0.hex_c2.Def_SzpiroConjecture_ConstantComputable_v2
-- name    : SzpiroConjecture_ConstantComputable_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:16.770935+00:00
-- url     : https://prove2.me/theorems/e0c2d991-5d02-5032-9f3d-de57676e45a6
-- title:
--   Szpiro constant is computable
-- statement:
--   States that the explicit constant function used in the field version of the Szpiro conjecture is computable.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:178

import Mathlib
import Definitions.hex_f9.hex_e0.Def_SzpiroConjecture_Arithmetic_ExplicitConstantsForm_sharpConstant_v2
import Definitions.hex_86.hex_65.Def_SzpiroConjecture_Corollaries_szpiroFieldSharpConst_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture

def ConstantComputable : Prop :=
  Computable₂ (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)


