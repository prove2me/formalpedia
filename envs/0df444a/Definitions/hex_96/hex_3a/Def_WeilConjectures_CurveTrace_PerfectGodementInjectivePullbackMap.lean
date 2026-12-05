-- Prove2me | Definitions.hex_96.hex_3a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackMap
-- name    : WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:35:44.519167+00:00
-- url     : https://prove2.me/theorems/963a171a-65b8-51fc-bb91-68e70267ba57
-- title:
--   The pulled-back Godement resolution maps to the injective resolution of the pullback
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `injectivePullbackOnPulledResolution f A`: the map from $f^{*}$ of the Godement resolution of $A$ to the injective resolution of $f^{*}A$, compatible with augmentations.
--
--   **Formalization Note.** Declarations of this bundle carry a local limit `set_option maxHeartbeats 600000 in`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_a6.Def_WeilConjectures_CurveTrace_ExtendedAugmentation
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_a1.hex_c1.Def_WeilConjectures_CurveTrace_PerfectGodementPulledResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pulled-back Godement resolution maps to the injective resolution of the pullback -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

theorem pulledNormalizedAugmentation_extended_square :
    (pulledNormalizedAugmentationPlus f A).hom ≫
        (mapExtendIso (smallEtalePullback f) (Normalized.complex Y A)).inv =
      ((smallEtalePullback f).mapCochainComplexSingleFunctor 0).inv.app A ≫
        ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.augmentationPlus Y A).hom :=
  extendedAugmentation_map_square (smallEtalePullback f) (Normalized.augmentation Y A)

/-- The map from the pulled-back Godement resolution to the injective resolution of the pullback. -/
def injectivePullbackOnPulledResolution :
    pulledNormalizedExtended f A ⟶
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex :=
  (mapExtendIso (smallEtalePullback f) (Normalized.complex Y A)).inv ≫
    ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (Normalized.injectiveComparison Y A) ≫
    (exactMappedInjectiveResolutionCochainIso (smallEtalePullback f) (CompactSupportModel.resolution A)).inv ≫
    injectiveCoefficientMap
      (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A))
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)) (𝟙 _)

set_option maxHeartbeats 600000 in
theorem injectivePullbackOnPulledResolution_augmentation :
    (pulledNormalizedAugmentationPlus f A).hom ≫ injectivePullbackOnPulledResolution f A =
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).ι' := by
  have hA : (Normalized.augmentationPlus Y A).hom ≫ Normalized.injectiveComparison Y A =
      (CompactSupportModel.resolution A).ι' := resolutionToInjective_augmentation _ _ _
  have hm :
      (((smallEtalePullback f).mapCochainComplexSingleFunctor 0).inv.app A ≫
        ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.augmentationPlus Y A).hom) ≫
        ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.injectiveComparison Y A) =
      ((smallEtalePullback f).mapCochainComplexSingleFunctor 0).inv.app A ≫
        ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CompactSupportModel.resolution A).ι' := by
    rw [Category.assoc, ← Functor.map_comp, hA]
  simp only [injectivePullbackOnPulledResolution, ← Category.assoc]
  rw [pulledNormalizedAugmentation_extended_square]
  rw [hm, ← exactMappedInjectiveResolution_augmentation (smallEtalePullback f) (CompactSupportModel.resolution A)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [injectiveCoefficientMap_augmentation]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.CurveTrace.Godement


