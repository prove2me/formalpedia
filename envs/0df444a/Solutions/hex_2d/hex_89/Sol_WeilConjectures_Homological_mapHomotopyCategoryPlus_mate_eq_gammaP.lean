-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategoryPlus_mate_eq_gammaP
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:04.66298+00:00
-- url     : https://prove2.me/submissions/ad512bc7-85a3-40b4-b00e-df22c6c0d64c

import Mathlib
import Theorems.hex_6b.hex_cc.Thm_WeilConjectures_TraceFormula_Additivity_gammaP_app_quotient
import Theorems.hex_4a.hex_a5.Thm_WeilConjectures_Homological_mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mapHomotopyCategoryPlus_mate_eq_gammaP`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (gammaP gammaP_app_quotient)

namespace WeilConjectures.Homological

section Comparison

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

end Comparison

section BaseChange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D] [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁] [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects] in

/-- The mate of the termwise exchange on $K^+$ -/
theorem _root_.solution (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (K : HomotopyCategory.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L₂))).inv.app K ≫
        ((mateEquiv (mapHomotopyCategoryPlusAdjunction adj₁)
          (mapHomotopyCategoryPlusAdjunction adj₂)).symm
            (mapHomotopyCategoryPlusExchange ε)).app K =
      (gammaP L₁ ((mateEquiv adj₁ adj₂).symm ε.hom)).app K := by
  obtain ⟨M, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  erw [mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient, gammaP_app_quotient]
  have hc : (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L₂))).inv.app
      ((HomotopyCategory.Plus.quotient A).obj M) = 𝟙 _ := by
    apply (HomotopyCategory.Plus.ι D).map_injective
    simp [Functor.mapHomotopyCategoryPlusCompIso, Functor.mapHomotopyCategoryCompIso]
    erw [Quotient.natTransLift_app]
    have h0 : (Functor.mapHomologicalComplexCompIso (Iso.refl (P ⋙ L₂)) (.up ℤ)).inv.app M.obj =
        𝟙 _ := by ext n; simp; rfl
    exact (congrArg (HomotopyCategory.quotient D (.up ℤ)).map h0).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [hc]
  erw [Category.id_comp]
  congr 1

end BaseChange

end WeilConjectures.Homological
end

end
