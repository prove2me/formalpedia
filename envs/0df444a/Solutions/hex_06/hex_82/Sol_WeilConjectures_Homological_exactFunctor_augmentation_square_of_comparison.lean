-- Prove2me | solution 1 for WeilConjectures.Homological.exactFunctor_augmentation_square_of_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:08.957744+00:00
-- url     : https://prove2.me/submissions/0168799c-9b62-434e-bd1a-7ea9699c74b2

import Mathlib
import Theorems.hex_0d.hex_76.Thm_WeilConjectures_CurveTrace_exactFunctorSingleFactor_hom
import Theorems.hex_be.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_psiZ_comm
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactFunctor_augmentation_square_of_comparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (ψZ psiZ_comm)

namespace WeilConjectures.Homological

section Carre

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

include hψ in

/-- Augmentation square of a comparison of resolutions under an exact functor -/
theorem _root_.solution :
    (F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
        (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
          DerivedCategory.Q.map R'.ι' =
      F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y ≫ DerivedCategory.Q.map R.ι') ≫
        F.mapDerivedCategoryFactors.hom.app R.cochainComplex ≫
          DerivedCategory.Q.map (ψZ F R R' ψ) := by
  rw [WeilConjectures.CurveTrace.exactFunctorSingleFactor_hom, ← WeilConjectures.TraceFormula.Proj.psiZ_comm F R R' ψ hψ]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [F.mapDerivedCategoryFactors_hom_naturality_assoc,
    ← Functor.map_comp_assoc DerivedCategory.Q, Iso.hom_inv_id_app]
  erw [DerivedCategory.Q.map_id, Category.id_comp]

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
