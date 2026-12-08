-- Prove2me | Definitions.hex_71.hex_63.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_LangSilverman
-- name    : LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_LangSilverman
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:33.563819+00:00
-- url     : https://prove2.me/theorems/71635b9f-34f4-527d-8e17-75114f818cad
-- title:
--   Lang Silverman height lower bound
-- statement:
--   The statement that for nonzero dimension, whenever a point generates the variety, the invariants of the variety are bounded by a uniform constant times the canonical height of that point.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:355

import Mathlib
import Definitions.hex_f7.hex_01.Def_LangSilvermanConjecture_CanonicalHeights_Below
import Definitions.hex_00.hex_a1.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_canon
import Definitions.hex_5f.hex_c5.Def_LangSilvermanConjecture_CanonicalHeights_Generates
import Definitions.hex_b1.hex_59.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_ForAllData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
namespace CanonicalHeights.PolynomialBounds
open Module Arithmetic.AbelianHeights

def LangSilverman : Prop := ForAllData fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)


