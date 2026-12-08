-- Prove2me | Definitions.hex_15.hex_99.Def_EffectiveRoth_ExplicitBounds_RothTheorem_rpow_lt_abs_sub_of_rothExplicitThreshold_v2
-- name    : EffectiveRoth_ExplicitBounds_RothTheorem_rpow_lt_abs_sub_of_rothExplicitThreshold_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:31.434125+00:00
-- url     : https://prove2.me/theorems/159945d8-b12e-5c9b-a498-a9b7ee7d1940
-- title:
--   Explicit effective Roth bound
-- statement:
--   A statement that for algebraic $\alpha$ of degree at least 2, any rational $x/y$ with $\log y$ above an explicit threshold satisfies $y^{-2-1/(n+1)}<|\alpha-x/y|$.
-- source:
--   alpo.ge/statements_only, EffectiveRoth.lean:15

import Mathlib
import Definitions.hex_5c.hex_2f.Def_EffectiveRoth_ExplicitBounds_RothTheorem_rothExplicitThreshold_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRoth
namespace ExplicitBounds.RothTheorem

def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop := ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|


