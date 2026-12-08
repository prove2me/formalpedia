-- Prove2me | Definitions.hex_b1.hex_59.Def_LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_ForAllData
-- name    : LangSilvermanConjecture_CanonicalHeights_PolynomialBounds_ForAllData
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:26.927581+00:00
-- url     : https://prove2.me/theorems/b159b8d0-9e7f-583a-a9e4-b272befa8313
-- title:
--   Uniform bound over all embedding data
-- statement:
--   Quantifies over all number fields, abelian varieties and embeddings, and applies a given property with a bound of the form $(2[K:\mathbb{Q}])$ raised to an Ackermann function value in the dimension.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:352

import Mathlib
import Definitions.hex_08.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
import Definitions.hex_e8.hex_8a.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
namespace CanonicalHeights.PolynomialBounds
open Module Arithmetic.AbelianHeights

def ForAllData (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, Embedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : Embedding A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)


