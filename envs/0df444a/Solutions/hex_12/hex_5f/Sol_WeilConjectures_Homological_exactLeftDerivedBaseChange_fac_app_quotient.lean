-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:32.276867+00:00
-- url     : https://prove2.me/submissions/e6a88b84-c679-4bd1-a6bb-4105b4492661

import Mathlib
import Theorems.hex_39.hex_c0.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app
import Theorems.hex_4a.hex_a5.Thm_WeilConjectures_Homological_mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

/-- The abstract derived base change map on the image of a complex -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (L : CochainComplex.Plus A) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj L)) =
      (pullFactors L₂).hom.app
          (P.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient D).map
            (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj L))
            (Y := P'.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj L))
            (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex
              ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app L.obj))) ≫
          P'.rightDerivedFunctorPlusUnit.app
            (L₁.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj L)) ≫
            P'.rightDerivedFunctorPlus.map
              ((pullFactors L₁).inv.app ((HomotopyCategory.Plus.quotient A).obj L)) := by
  rw [exactLeftDerivedBaseChange_fac_app,
    mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient]

end WeilConjectures.Homological
end

end
