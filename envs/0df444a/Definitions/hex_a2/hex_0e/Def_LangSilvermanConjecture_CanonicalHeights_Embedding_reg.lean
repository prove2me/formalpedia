-- Prove2me | Definitions.hex_a2.hex_0e.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_reg
-- name    : LangSilvermanConjecture_CanonicalHeights_Embedding_reg
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:06.271584+00:00
-- url     : https://prove2.me/theorems/a20e0628-3abf-5937-989d-fd19d19b1b6e
-- title:
--   Regulator of points from canonical heights
-- statement:
--   The determinant of the matrix built from the canonical height pairing, with entries $(\hat h(P_i+P_j) - \hat h(P_i) - \hat h(P_j))/2$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:332

import Mathlib
import Definitions.hex_51.hex_02.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_TopFormModel_relFaltingsHeight
import Definitions.hex_00.hex_a1.Def_LangSilvermanConjecture_CanonicalHeights_Embedding_canon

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

def Embedding.reg (P : Fin r → RationalPoint A) : ℝ :=
  (Matrix.of fun i j => (c.canon (P i + P j) - c.canon (P i) - c.canon (P j)) / 2).det


