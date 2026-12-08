-- Prove2me | Definitions.hex_65.hex_ad.Def_AbcInequalityRationals_Statement_v2
-- name    : AbcInequalityRationals_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:13.685248+00:00
-- url     : https://prove2.me/theorems/65ada878-72e7-508d-9915-d7cb6180e589
-- title:
--   Abc inequality over the rationals (statement)
-- statement:
--   The proposition that the explicit abc inequality for natural numbers holds.
-- source:
--   alpo.ge/statements_only, AbcInequalityRationals.lean:46

import Mathlib
import Definitions.hex_ff.hex_d2.Def_AbcInequalityRationals_AbcStatement_AbcInequality_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityRationals

def Statement : Prop :=
  AbcStatement.AbcInequality


