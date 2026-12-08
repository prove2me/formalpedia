-- Prove2me | Definitions.hex_1c.hex_8d.Def_LangSilvermanConjecture_Statement
-- name    : LangSilvermanConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:06:21.300119+00:00
-- url     : https://prove2.me/theorems/1c8d3299-f0fc-5de9-a52b-9254b44bea3b
-- title:
--   Lang Silverman conjecture package
-- statement:
--   The conjunction of the three statements: the height lower bound, the uniform bounds over the ground field, and the height gap.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:376

import Mathlib
import Definitions.hex_12.hex_b7.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_HeightGap
import Definitions.hex_71.hex_63.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_LangSilverman
import Definitions.hex_4c.hex_7b.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_OverGround

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture

def Statement : Prop :=
  CanonicalHeights.PolynomialBounds.LangSilverman ∧ CanonicalHeights.PolynomialBounds.OverGround ∧ CanonicalHeights.PolynomialBounds.HeightGap


