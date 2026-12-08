-- Prove2me | Definitions.hex_69.hex_3f.Def_AbcInequalityFields_Arithmetic_FixedDegree_SharpInequalityFixedDegree_v2
-- name    : AbcInequalityFields_Arithmetic_FixedDegree_SharpInequalityFixedDegree_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:39.091388+00:00
-- url     : https://prove2.me/theorems/693f97ab-e57a-5d9b-93b5-c770f3605566
-- title:
--   Sharp abc inequality, fixed degree form
-- statement:
--   Asserts the sharp inequality in every degree $d$ with $\varepsilon = 1/(n+1)$ and a double exponential constant in $d$ and $n$.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:68

import Mathlib
import Definitions.hex_0e.hex_f3.Def_AbcInequalityFields_AbcStatement_SharpInequalityAt_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityFields
namespace Arithmetic.FixedDegree
open AbcStatement NumberField

def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)


