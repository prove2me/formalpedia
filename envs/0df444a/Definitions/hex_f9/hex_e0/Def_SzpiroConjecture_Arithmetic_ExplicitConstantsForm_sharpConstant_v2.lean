-- Prove2me | Definitions.hex_f9.hex_e0.Def_SzpiroConjecture_Arithmetic_ExplicitConstantsForm_sharpConstant_v2
-- name    : SzpiroConjecture_Arithmetic_ExplicitConstantsForm_sharpConstant_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:23.642571+00:00
-- url     : https://prove2.me/theorems/f9e0ed39-9cd9-5315-9a1b-de7e181a4b63
-- title:
--   Sharp Szpiro constant
-- statement:
--   An explicit constant depending on $d$ and $n$, given by a tower function of height $100(d+1)$ applied to $d+n$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:23

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Arithmetic.ExplicitConstantsForm

def sharpConstant (d n : ℕ) : ℕ := Common.AbcStatement.tower (100 * (d + 1)) (d + n)


