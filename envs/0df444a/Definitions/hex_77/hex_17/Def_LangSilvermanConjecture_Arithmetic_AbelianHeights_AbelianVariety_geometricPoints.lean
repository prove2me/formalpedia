-- Prove2me | Definitions.hex_77.hex_17.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_geometricPoints
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_geometricPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:55.521132+00:00
-- url     : https://prove2.me/theorems/7717435a-5bee-51d4-b483-05cb29ddafa6
-- title:
--   Geometric points of an abelian variety
-- statement:
--   The points of an abelian variety over a number field $K$ with values in the algebraic closure of $\mathbb{Q}$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:163

import Mathlib
import Definitions.hex_84.hex_42.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_points

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]
section NumberField
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev geometricPoints (A : AbelianVariety K) : Type := A.points (algebraMap K (AlgebraicClosure ℚ))


