-- Prove2me | Definitions.hex_ff.hex_d2.Def_AbcInequalityRationals_AbcStatement_AbcInequality_v2
-- name    : AbcInequalityRationals_AbcStatement_AbcInequality_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:57.172415+00:00
-- url     : https://prove2.me/theorems/ffd286ab-1c2e-56eb-9755-1ff577cb1488
-- title:
--   Explicit abc inequality over the integers
-- statement:
--   Asserts the natural number abc inequality for $\varepsilon = 1/(n+1)$ with an explicit tower of exponentials constant in $n$.
-- source:
--   alpo.ge/statements_only, AbcInequalityRationals.lean:40

import Mathlib
import Definitions.hex_ea.hex_04.Def_AbcInequalityRationals_AbcStatement_NaturalInequalityAt_v2
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityRationals
section
namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (Common.AbcStatement.tower 3 (12 * n + 90) : ℕ)


