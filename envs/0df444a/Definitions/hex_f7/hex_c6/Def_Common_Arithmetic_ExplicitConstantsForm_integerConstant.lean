-- Prove2me | Definitions.hex_f7.hex_c6.Def_Common_Arithmetic_ExplicitConstantsForm_integerConstant
-- name    : Common_Arithmetic_ExplicitConstantsForm_integerConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:24.000875+00:00
-- url     : https://prove2.me/theorems/f7c69f9d-52f6-5432-b630-cc27621366c1
-- title:
--   Integer constant as a tower
-- statement:
--   An explicit constant defined as a tower of twos of height 3 applied to $12n+90$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:31 (identical copy shared by SzpiroConjecture.lean, SzpiroConjectureSharp.lean)

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.ExplicitConstantsForm
open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)


