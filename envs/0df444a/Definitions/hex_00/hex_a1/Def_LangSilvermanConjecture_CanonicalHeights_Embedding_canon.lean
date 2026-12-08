-- Prove2me | Definitions.hex_00.hex_a1.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_canon
-- name    : LangSilvermanConjecture_CanonicalHeights_Embedding_canon
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:08.20996+00:00
-- url     : https://prove2.me/theorems/00a15c2b-76f2-57c8-8bc6-1d8d649050fb
-- title:
--   Canonical height from an embedding
-- statement:
--   The limit of the embedding height of $nP$ divided by $n^2$ as $n$ tends to infinity.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:330

import Mathlib
import Definitions.hex_5e.hex_ac.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints
import Definitions.hex_e8.hex_8a.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic.AbelianHeights
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}
variable [NumberField K] (c : Embedding A m)

def Embedding.canon (P : RationalPoint A) : ℝ := limUnder atTop fun n : ℕ => c.height (n • P) / n ^ 2


