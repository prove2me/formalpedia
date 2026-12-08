-- Prove2me | Definitions.hex_55.hex_9a.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_AllFieldsAt_v2
-- name    : AbcInequalityRelative_Arithmetic_ConstantSlope_AllFieldsAt_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:27.306071+00:00
-- url     : https://prove2.me/theorems/559a1e69-1b69-59c7-852b-ab2aa34e2323
-- title:
--   Abc inequality with constant slopes
-- statement:
--   A predicate bounding the height of $x \ne 0,1$ in any number field by $A$ times the radical, $B$ times a discriminant term, and a degree term with constants $C$, $E$.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:43

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_8f.hex_e2.Def_Common_AbcStatement_logarithmicRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.ConstantSlope
open NumberField Module

def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  Common.AbcStatement.absoluteLogHeight x ≤ A * Common.AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E


