-- Prove2me | solution 1 for WeilConjectures.Homological.exactPlusResolution_augmentation_square_of_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:23.253679+00:00
-- url     : https://prove2.me/submissions/15fd78b3-4f41-4b91-86fc-ab330d01a036

import Mathlib
import Definitions.hex_79.hex_28.Def_WeilConjectures_Homological_ResolutionPlusComparison
import Theorems.hex_e8.hex_e1.Thm_WeilConjectures_TraceFormula_Additivity_pullQIso_eq_mapPlusQIso
import Theorems.hex_06.hex_82.Thm_WeilConjectures_Homological_exactFunctor_augmentation_square_of_comparison
import Theorems.hex_3e.hex_7e.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_app_iota
import Theorems.hex_9b.hex_be.Thm_WeilConjectures_Homological_toResolutionPlus_iota
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactPlusResolution_augmentation_square_of_comparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus exactPlusSingleNatIso)

namespace WeilConjectures.Homological

section Carre

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- Augmentation square of a comparison of resolutions in $D^+$ -/
theorem _root_.solution :
    (exactPlusSingleNatIso F 0).hom.app Y ≫ toResolutionPlus R' =
      (pullPlus F).map (toResolutionPlus R) ≫ (pullQIso F (resolutionPlus R)).hom ≫
        DerivedCategory.Plus.Q.map (resolutionPlusComparison F R R' ψ) := by
  rw [pullQIso_eq_mapPlusQIso]
  let LR := resolutionPlus R
  let FLR := F.mapCochainComplexPlus.obj LR
  have hQ := plusQIso_naturality (resolutionPlusComparison F R R' ψ)
  have hS := WeilConjectures.Homological.exactPlusSingleNatIso_hom_app_iota F Y
  have hJ := WeilConjectures.Homological.toResolutionPlus_iota R'
  have hR := WeilConjectures.Homological.toResolutionPlus_iota R
  have hR' : DerivedCategory.Plus.ι.map (toResolutionPlus R) ≫ (plusQIso LR).hom =
      (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫
        DerivedCategory.Q.map R.ι' := by
    rw [hR]
    simp only [LR, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hm := congrArg F.mapDerivedCategory.map hR'
  rw [Functor.map_comp] at hm
  have hp : DerivedCategory.Plus.ι.map (mapPlusQIso F LR).hom ≫ (plusQIso FLR).hom =
      F.mapDerivedCategory.map (plusQIso LR).hom ≫
        F.mapDerivedCategoryFactors.hom.app LR.obj := by
    simp only [FLR, mapPlusQIso, Functor.preimageIso_hom, Functor.map_preimage,
      Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hr : DerivedCategory.Plus.ι.map ((pullPlus F).map (toResolutionPlus R)) =
      F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map (toResolutionPlus R)) := rfl
  apply DerivedCategory.Plus.ι.map_injective
  apply (cancel_mono (plusQIso (resolutionPlus R')).hom).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [hQ, hS, hJ, reassoc_of% hp, hr]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hm]
  exact exactFunctor_augmentation_square_of_comparison F R R' ψ hψ

end Carre

section Resolution

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {P : A ⥤ C}
  {P' : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [P.Additive]
  [P'.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects]
  {X : A}
  (R : InjectiveResolution X)
  (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Resolution

end WeilConjectures.Homological
end

end
