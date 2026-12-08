-- Prove2me | Definitions.hex_0e.hex_f3.Def_AbcInequalityFields_AbcStatement_SharpInequalityAt_v2
-- name    : AbcInequalityFields_AbcStatement_SharpInequalityAt_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:26.994319+00:00
-- url     : https://prove2.me/theorems/0ef318b1-3b25-5083-bfb7-f61c54cdd0a5
-- title:
--   Sharp abc inequality in degree d
-- statement:
--   A predicate with parameters $d$, $\varepsilon$, $C$: for every number field of degree $d$ and $x \ne 0,1$, the height is at most $(1+\varepsilon)$ times radical plus discriminant term, plus $C$.
-- source:
--   alpo.ge/statements_only, AbcInequalityFields.lean:45

import Mathlib
import Definitions.hex_d6.hex_22.Def_Common_AbcStatement_absoluteLogHeight
import Definitions.hex_8f.hex_e2.Def_Common_AbcStatement_logarithmicRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityFields
section
namespace AbcStatement
open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    Common.AbcStatement.absoluteLogHeight x ≤ (1 + ε) * (Common.AbcStatement.logarithmicRadical x + log |(discr F : ℝ)| / d) + C


