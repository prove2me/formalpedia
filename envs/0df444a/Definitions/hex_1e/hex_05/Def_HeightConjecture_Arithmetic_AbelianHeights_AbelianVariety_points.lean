-- Prove2me | Definitions.hex_1e.hex_05.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_points
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_points
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:01.131919+00:00
-- url     : https://prove2.me/theorems/1e054783-ee19-52ec-9352-241f6098d0ae
-- title:
--   Points of an abelian variety over a ring
-- statement:
--   The additive group of morphisms from $\operatorname{Spec} R$ to the abelian variety over $\operatorname{Spec} F$, for a ring $R$ with a map from $F$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:77

import Mathlib
import Definitions.hex_f6.hex_90.Def_Common_Arithmetic_AbelianHeights_AbelianVariety_specOver
import Definitions.hex_90.hex_b1.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

def points (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (Common.Arithmetic.AbelianHeights.AbelianVariety.specOver i ⟶ A.toOver)


