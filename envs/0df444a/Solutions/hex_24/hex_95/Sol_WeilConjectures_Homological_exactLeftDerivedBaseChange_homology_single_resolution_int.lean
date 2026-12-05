-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_int
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:31.521153+00:00
-- url     : https://prove2.me/submissions/f22e5611-506a-4294-b46f-3920ed622e81

import Mathlib
import Theorems.hex_45.hex_83.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso
import Theorems.hex_1d.hex_51.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_hom_app_Q

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_homology_single_resolution_int`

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
open WeilConjectures.TraceFormula.Proj (ψZ)
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus exactPlusSingleNatIso derivedPushResolutionIso exactPlusHomologyNatIso cochainPlusHomologyNatIsoReadback)

namespace WeilConjectures.Homological

section Homologie

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Homologie

section Resolution

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A} (R : InjectiveResolution X) (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- Cohomology of the abstract derived base change map on resolutions indexed by $\mathbb Z$ -/
theorem _root_.solution (n : ℤ) :
    (exactPlusHomologyNatIso L₂ n).inv.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ 0).hom.app X)) ≫
          (DerivedCategory.Plus.homologyFunctor D n).map (derivedPushResolutionIso P' R').hom ≫
            (cochainPlusHomologyNatIsoReadback D n).hom.app
              (P'.mapCochainComplexPlus.obj (resolutionPlus R')) =
      L₂.map ((DerivedCategory.Plus.homologyFunctor C n).map (derivedPushResolutionIso P R).hom ≫
          (cochainPlusHomologyNatIsoReadback C n).hom.app
            (P.mapCochainComplexPlus.obj (resolutionPlus R))) ≫
        ((HomologicalComplex.sc (P.mapCochainComplexPlus.obj (resolutionPlus R)).obj n).mapHomologyIso
          L₂).inv ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex
                ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app R.cochainComplex ≫
              (P'.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψZ L₁ R R' ψ)) n := by
  have hα := exactLeftDerivedBaseChange_app_single_derivedPushResolutionIso adj₁ adj₂ ε R R' ψ hψ
  have hβ := exactPlusHomologyNatIso_hom_app_Q L₂
    (P.mapCochainComplexPlus.obj (resolutionPlus R)) n
  have hβ' : (exactPlusHomologyNatIso L₂ n).inv.app
        (DerivedCategory.Plus.Q.obj (P.mapCochainComplexPlus.obj (resolutionPlus R))) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (pullQIso L₂ (P.mapCochainComplexPlus.obj (resolutionPlus R))).hom ≫
          (cochainPlusHomologyNatIsoReadback D n).hom.app
            (L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj (resolutionPlus R))) =
      L₂.map ((cochainPlusHomologyNatIsoReadback C n).hom.app
          (P.mapCochainComplexPlus.obj (resolutionPlus R))) ≫
        ((HomologicalComplex.sc (P.mapCochainComplexPlus.obj (resolutionPlus R)).obj n).mapHomologyIso
          L₂).inv := by
    rw [← cancel_epi ((exactPlusHomologyNatIso L₂ n).hom.app
        (DerivedCategory.Plus.Q.obj (P.mapCochainComplexPlus.obj (resolutionPlus R)))),
      Iso.hom_inv_id_app_assoc, reassoc_of% hβ, Iso.hom_inv_id, Category.comp_id]
  have hn := (exactPlusHomologyNatIso L₂ n).inv.naturality (derivedPushResolutionIso P R).hom
  simp only [Functor.comp_map] at hn
  have hc := (cochainPlusHomologyNatIsoReadback D n).hom.naturality
    (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj (resolutionPlus R)))
    (Y := P'.mapCochainComplexPlus.obj (resolutionPlus R'))
    (ObjectProperty.homMk
        (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj (resolutionPlus R)))
        (Y := P'.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj (resolutionPlus R)))
        ((NatTrans.mapHomologicalComplex
          ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app (resolutionPlus R).obj) ≫
      P'.mapCochainComplexPlus.map (resolutionPlusComparison L₁ R R' ψ))
  simp only [Functor.comp_map] at hc
  rw [← Functor.map_comp_assoc, Category.assoc, hα, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, ← reassoc_of% hn]
  erw [hc]
  rw [reassoc_of% hβ', L₂.map_comp, Category.assoc]
  rfl

end Resolution

end WeilConjectures.Homological
end

end
