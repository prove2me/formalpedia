-- Prove2me | Definitions.hex_8f.hex_8f.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_geometricPoints
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_geometricPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:56.826178+00:00
-- url     : https://prove2.me/theorems/8f8fef36-bdc1-5c3b-9ad0-74953c1a4698
-- title:
--   Geometric points of an abelian variety
-- statement:
--   The points of an abelian variety over a number field $K$ with values in the algebraic closure of $\mathbb{Q}$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:110

import Mathlib
import Definitions.hex_1e.hex_05.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_points

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]
section NumberField
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev geometricPoints (A : AbelianVariety K) : Type := A.points (algebraMap K (AlgebraicClosure ℚ))


