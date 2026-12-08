-- Prove2me | Definitions.hex_c2.hex_b5.Def_AbcInequalityRelative_Arithmetic_RelativeForm_RelativeAt_v2
-- name    : AbcInequalityRelative_Arithmetic_RelativeForm_RelativeAt_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:27.424503+00:00
-- url     : https://prove2.me/theorems/c2b5b3dd-0eea-5f4b-8770-00a37552cdab
-- title:
--   Relative abc inequality at given parameters
-- statement:
--   For number fields $k \subseteq F$ of relative degree $r$, bounds the height of $x \ne 0,1$ by a radical and discriminant term plus a term depending on $k$ with constants $C$, $E$.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:25

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_8f.hex_e2.Def_Common_AbcStatement_logarithmicRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative
namespace Arithmetic.RelativeForm
open NumberField Module

def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    Common.AbcStatement.absoluteLogHeight x ≤ (1 + 1 / ((n : ℝ) + 1)) * (Common.AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)


