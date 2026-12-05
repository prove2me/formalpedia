-- Prove2me | solution 1 for WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:03.854659+00:00
-- url     : https://prove2.me/submissions/ef1ea8d7-d2cc-4952-8d8b-547363335283

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Theorems.hex_47.hex_f8.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_counit_fac
import Theorems.hex_96.hex_ab.Thm_WeilConjectures_Homological_exactLeftDerivedRightAdjunction_unit_fac
import Theorems.hex_b2.hex_83.Thm_WeilConjectures_Homological_mateEquiv_symm_derived_fac
import Theorems.hex_2c.hex_51.Thm_WeilConjectures_Homological_rightDerivedExchange_fac_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app`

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

/-- The abstract derived base change map read through the derived units -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (K : HomotopyCategory.Plus A) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app K) ≫
        (exactLeftDerivedBaseChange adj₁ adj₂ ε).app (DerivedCategory.Plus.Qh.obj K) =
      (pullFactors L₂).hom.app (P.mapHomotopyCategoryPlus.obj K) ≫
        DerivedCategory.Plus.Qh.map
          (((mateEquiv (mapHomotopyCategoryPlusAdjunction adj₁)
              (mapHomotopyCategoryPlusAdjunction adj₂)).symm
            (mapHomotopyCategoryPlusExchange ε)).app K) ≫
          P'.rightDerivedFunctorPlusUnit.app (L₁.mapHomotopyCategoryPlus.obj K) ≫
            P'.rightDerivedFunctorPlus.map ((pullFactors L₁).inv.app K) := by
  exact mateEquiv_symm_derived_fac
      (mapHomotopyCategoryPlusAdjunction adj₁) (mapHomotopyCategoryPlusAdjunction adj₂)
      (exactLeftDerivedRightAdjunction adj₁) (exactLeftDerivedRightAdjunction adj₂)
      (mapHomotopyCategoryPlusExchange ε) (rightDerivedExchange ε).hom
      P.rightDerivedFunctorPlusUnit P'.rightDerivedFunctorPlusUnit
      R₂.rightDerivedFunctorPlusUnit R₁.rightDerivedFunctorPlusUnit
      (pullFactors L₂) (pullFactors L₁)
      (fun K ↦ exactLeftDerivedRightAdjunction_unit_fac _ K)
      (fun M ↦ exactLeftDerivedRightAdjunction_counit_fac _ M)
      (fun N ↦ rightDerivedExchange_fac_app ε N) K

end WeilConjectures.Homological
end

end
