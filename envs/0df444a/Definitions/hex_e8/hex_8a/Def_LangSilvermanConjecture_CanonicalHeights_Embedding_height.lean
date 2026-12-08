-- Prove2me | Definitions.hex_e8.hex_8a.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_height
-- name    : LangSilvermanConjecture_CanonicalHeights_Embedding_height
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:56.560647+00:00
-- url     : https://prove2.me/theorems/e88a141b-4676-512f-bfdd-0a47d761b3cc
-- title:
--   Height from an embedding
-- statement:
--   The real-valued height of a rational point defined from the embedding data as a supremum of log heights of section ratios, divided by the degree of the field.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:327

import Mathlib
import Definitions.hex_b5.hex_e7.Def_LangSilvermanConjecture_CanonicalHeights_Embedding
import Definitions.hex_ff.hex_db.Def_LangSilvermanConjecture_CanonicalHeights_RationalPoint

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

def Embedding.height (P : RationalPoint A) : ℝ :=
  (⨆ j, Height.logHeight fun i => sectionValue (toMul P).left _ (c.s j i)) / finrank ℚ K


