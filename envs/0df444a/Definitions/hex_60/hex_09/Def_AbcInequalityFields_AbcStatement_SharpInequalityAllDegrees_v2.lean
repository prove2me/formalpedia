-- Prove2me | Definitions.hex_60.hex_09.Def_AbcInequalityFields_AbcStatement_SharpInequalityAllDegrees_v2
-- name    : AbcInequalityFields_AbcStatement_SharpInequalityAllDegrees_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:44.207081+00:00
-- url     : https://prove2.me/theorems/6009d9a1-e0c6-51cc-a8cc-1d3ffb40f1c5
-- title:
--   Sharp abc inequality, all degrees
-- statement:
--   Asserts the sharp inequality in every degree $d$ with $\varepsilon = 1/(n+1)$ and an explicit tower-type constant depending on $d$ and $n$.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:57

import Mathlib
import Definitions.hex_0e.hex_f3.Def_AbcInequalityFields_AbcStatement_SharpInequalityAt_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityFields
section
namespace AbcStatement

def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)


