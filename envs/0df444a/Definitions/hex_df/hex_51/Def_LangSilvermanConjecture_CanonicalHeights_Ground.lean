-- Prove2me | Definitions.hex_df.hex_51.Def_LangSilvermanConjecture_CanonicalHeights_Ground
-- name    : LangSilvermanConjecture_CanonicalHeights_Ground
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:01.955073+00:00
-- url     : https://prove2.me/theorems/df51acf8-778a-52f7-9857-9f8d597702ad
-- title:
--   Number fields inside the algebraic closure of the rationals
-- statement:
--   The type of intermediate fields between $\mathbb{Q}$ and its algebraic closure.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:300

import Mathlib
import Definitions.hex_90.hex_e5.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety
import Definitions.hex_ce.hex_f7.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_sectionValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic.AbelianHeights
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)

abbrev Ground := IntermediateField ℚ (AlgebraicClosure ℚ)


