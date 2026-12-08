-- Prove2me | Definitions.hex_bc.hex_19.Def_SzpiroConjecture_Corollaries_szpiroIndex_v2
-- name    : SzpiroConjecture_Corollaries_szpiroIndex_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:23.740486+00:00
-- url     : https://prove2.me/theorems/bc196c2b-5ee5-5645-b4d5-990c0e04dd1d
-- title:
--   Szpiro index
-- statement:
--   The natural number $36m+40$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:79

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries
open IsDedekindDomain NumberField Real Module

def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40


