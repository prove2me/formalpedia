-- Prove2me | Definitions.hex_12.hex_b7.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_HeightGap
-- name    : LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_HeightGap
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:50.296643+00:00
-- url     : https://prove2.me/theorems/12b7b444-60be-58e4-84aa-f32dba30e2f1
-- title:
--   Height gap and counting points of bounded height
-- statement:
--   The statement that nontorsion points have canonical height at least a uniform inverse constant, and that in a subgroup of rank at most $r$ the number of points of height at most $T$ is bounded by a uniform polynomial expression.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:357

import Mathlib
import Definitions.hex_00.hex_a1.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_canon
import Definitions.hex_b1.hex_59.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_ForAllData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
namespace CanonicalHeights.PolynomialBounds
open Module Arithmetic.AbelianHeights

def HeightGap : Prop := ForAllData fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoint A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)


