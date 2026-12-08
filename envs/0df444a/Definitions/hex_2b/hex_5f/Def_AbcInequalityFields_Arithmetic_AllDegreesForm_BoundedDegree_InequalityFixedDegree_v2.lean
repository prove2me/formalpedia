-- Prove2me | Definitions.hex_2b.hex_5f.Def_AbcInequalityFields_Arithmetic_AllDegreesForm_BoundedDegree_InequalityFixedDegree_v2
-- name    : AbcInequalityFields_Arithmetic_AllDegreesForm_BoundedDegree_InequalityFixedDegree_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:28.828281+00:00
-- url     : https://prove2.me/theorems/2b5f7be0-61af-548c-bedb-08134e878eb5
-- title:
--   Fixed degree abc inequality with explicit constants
-- statement:
--   For all number fields and $x \ne 0,1$, the height is bounded by $(1+1/(t+1))$ times the radical plus an explicit constant times a discriminant and degree term.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:76

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_8f.hex_e2.Def_Common_AbcStatement_logarithmicRadical
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityFields
namespace Arithmetic.AllDegreesForm.BoundedDegree
open NumberField Module

def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  Common.AbcStatement.absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * Common.AbcStatement.logarithmicRadical x + (Common.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))


