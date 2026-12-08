-- Prove2me | Definitions.hex_e9.hex_fa.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_Over
-- name    : LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_Over
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:00:56.471954+00:00
-- url     : https://prove2.me/theorems/e9fafe31-71aa-5eb6-b6d0-89bb86a369fb
-- title:
--   Invariant bound over an abelian variety
-- statement:
--   A predicate that $H \ge 1$ and every regular top form model has relative height below $H$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:367

import Mathlib
import Definitions.hex_93.hex_23.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_RelativeForm_HeightBelow
import Definitions.hex_f7.hex_01.Def_LangSilvermanConjecture_CanonicalHeights_Below

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
namespace CanonicalHeights.PolynomialBounds
open Arithmetic.AbelianHeights

def Over {K : Ground} [NumberField K] (A : AbelianVariety K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : TopFormModel K A.functionField A.dim, ω.Regular → RelativeForm.HeightBelow K A ω H


