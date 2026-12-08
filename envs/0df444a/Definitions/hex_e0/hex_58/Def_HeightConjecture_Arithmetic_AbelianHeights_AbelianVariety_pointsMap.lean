-- Prove2me | Definitions.hex_e0.hex_58.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_pointsMap
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_pointsMap
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:28.136584+00:00
-- url     : https://prove2.me/theorems/e05830d0-aeb1-59a7-996c-f8c592b874d3
-- title:
--   Functoriality of points under ring maps
-- statement:
--   The additive group homomorphism between point groups induced by a ring homomorphism compatible with the structure maps.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:84

import Mathlib
import Definitions.hex_36.hex_67.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

def pointsMap (A : AbelianVariety F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.points i →+ A.points i' where
  toFun P := Additive.ofMul ((Over.homMk (U := Common.Arithmetic.AbelianHeights.AbelianVariety.specOver i') (V := Common.Arithmetic.AbelianHeights.AbelianVariety.specOver i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))


