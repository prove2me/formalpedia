-- Prove2me | Definitions.hex_4c.hex_7b.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_OverGround
-- name    : LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_OverGround
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:43.181283+00:00
-- url     : https://prove2.me/theorems/4c7b188a-78d6-5fd9-aacf-d53330090173
-- title:
--   Uniform bounds over the ground field
-- statement:
--   The statement that for nonzero dimension, generating points, generating sets of points of bounded height, and independent generating tuples give height bounds in terms of canonical heights and the regulator.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:370

import Mathlib
import Definitions.hex_a2.hex_0e.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_reg
import Definitions.hex_5f.hex_c5.Def_LangSilvermanConjecture_CanonicalHeights_Generates
import Definitions.hex_b1.hex_59.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_ForAllData
import Definitions.hex_e9.hex_fa.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_Over

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
namespace CanonicalHeights.PolynomialBounds
open Arithmetic.AbelianHeights

def OverGround : Prop := ForAllData fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, Generates {P} → Over A (B * c.canon P)) ∧
  (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
    Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)


