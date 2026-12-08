-- Prove2me | Definitions.hex_8e.hex_c3.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_pointsMap
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_pointsMap
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:49.199257+00:00
-- url     : https://prove2.me/theorems/8ec3d7ef-9367-534b-bb96-94d538e2d1c2
-- title:
--   Functoriality of points under ring maps
-- statement:
--   The additive group homomorphism between point groups induced by a ring homomorphism compatible with the structure maps.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:131

import Mathlib
import Definitions.hex_5e.hex_ac.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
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


