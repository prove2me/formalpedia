-- Prove2me | Definitions.hex_86.hex_65.Def_SzpiroConjecture_Corollaries_szpiroFieldSharpConst_v2
-- name    : SzpiroConjecture_Corollaries_szpiroFieldSharpConst_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:00.522509+00:00
-- url     : https://prove2.me/theorems/8665f621-72a5-575f-87ed-22a5003d6407
-- title:
--   Szpiro sharp constant from a base constant
-- statement:
--   Turns a constant function $C$ into $7\,C(d, 36m+40)+72$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:87

import Mathlib
import Definitions.hex_bc.hex_19.Def_SzpiroConjecture_Corollaries_szpiroIndex_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries
open IsDedekindDomain NumberField Real Module

def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72


