-- Prove2me | Definitions.hex_84.hex_42.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_points
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_points
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:01.956241+00:00
-- url     : https://prove2.me/theorems/8442e5bc-6acb-5cfc-afd3-903c1197c03c
-- title:
--   Points of an abelian variety over a ring
-- statement:
--   The additive group of morphisms from $\operatorname{Spec} R$ to the abelian variety over $\operatorname{Spec} F$, for a ring $R$ with a map from $F$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:123

import Mathlib
import Definitions.hex_f6.hex_90.Def_Common_Arithmetic_AbelianHeights_AbelianVariety_specOver
import Definitions.hex_90.hex_e5.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

def points (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (Common.Arithmetic.AbelianHeights.AbelianVariety.specOver i ⟶ A.toOver)


