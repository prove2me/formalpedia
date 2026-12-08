-- Prove2me | Definitions.hex_09.hex_0a.Def_AbcInequalityRelative_Arithmetic_FixedDegree_AbcRelativeFixedDegree_v2
-- name    : AbcInequalityRelative_Arithmetic_FixedDegree_AbcRelativeFixedDegree_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:43.1017+00:00
-- url     : https://prove2.me/theorems/090a81fa-40b6-5ad2-b843-a9a6d520aa73
-- title:
--   Relative abc inequality, fixed degree
-- statement:
--   Asserts the relative inequality for all relative degrees $r$ and $n$ with explicit double exponential constants.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:35

import Mathlib
import Definitions.hex_c2.hex_b5.Def_AbcInequalityRelative_Arithmetic_RelativeForm_RelativeAt_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.FixedDegree
open NumberField

def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))


