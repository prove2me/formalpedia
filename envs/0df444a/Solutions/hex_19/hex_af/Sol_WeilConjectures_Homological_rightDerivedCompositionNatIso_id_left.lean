-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedCompositionNatIso_id_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:26.350676+00:00
-- url     : https://prove2.me/submissions/fba37876-74fc-49ab-94b5-bd13c7e63c1b

import Mathlib
import Definitions.hex_29.hex_5f.Def_WeilConjectures_Homological_DerivedPushCompositionNatIsoIdRightDefs
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_5e.hex_6f.Thm_WeilConjectures_Homological_pullFactors_id_hom_app

attribute [local instance] WeilConjectures.Homological.o3bc5gb1IdPresInjA WeilConjectures.Etale.o3bc5gb1PreservesInjective WeilConjectures.Etale.o3bc5gb1IdPreservesInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedCompositionNatIso_id_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso rightDerivedOfNatIso rightDerivedCompositionNatIso rightDerivedExactNatIso_unit)
open WeilConjectures.Homological

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Normalisation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "ppId" => WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso

section Composition

variable [EnoughInjectives A] [EnoughInjectives B]

open WeilConjectures.Etale.DerivedPushCocycle (rightDerivedOfNatIso_fac_app rightDerivedCompositionNatIso_fac_app_assoc mapHomotopyCategoryPlusCompIso_inv_app_quotient mapHomotopyCategoryPlusIso_hom_app_quotient qh_quotient_map_congr)

omit [EnoughInjectives B] in

/-- Normalization of the composition of right derived functors on the left -/
theorem _root_.solution (F : A ⥤ B) [F.Additive]
    (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIso (𝟭 A) F).hom.app K ≫
        F.rightDerivedFunctorPlus.map ((rightDerivedExactNatIso (𝟭 A)).hom.app K ≫
          (ppId A).hom.app K) =
      (rightDerivedOfNatIso (Functor.leftUnitor F)).hom.app K := by
  have key : (rightDerivedCompositionNatIso (𝟭 A) F).hom ≫
      Functor.whiskerRight ((rightDerivedExactNatIso (𝟭 A)).hom ≫ (ppId A).hom)
        F.rightDerivedFunctorPlus =
      (rightDerivedOfNatIso (Functor.leftUnitor F)).hom ≫ (Functor.leftUnitor _).inv := by
    refine Functor.rightDerived_ext _ (𝟭 A ⋙ F).rightDerivedFunctorPlusUnit
      (HomotopyCategory.Plus.quasiIso A) _ _ _ ?_
    refine NatTrans.ext (funext fun J ↦ ?_)
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective J
    have hu := rightDerivedExactNatIso_unit (𝟭 A) ((HomotopyCategory.Plus.quotient A).obj L)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.leftUnitor_inv_app, Category.comp_id, Functor.comp_obj]
    rw [rightDerivedCompositionNatIso_fac_app_assoc, rightDerivedOfNatIso_fac_app,
      mapHomotopyCategoryPlusCompIso_inv_app_quotient, mapHomotopyCategoryPlusIso_hom_app_quotient]
    erw [qh_quotient_map_congr (ψ := ObjectProperty.homMk
      ((NatTrans.mapHomologicalComplex (Functor.leftUnitor F).hom (ComplexShape.up ℤ)).app L.obj))
      (by ext n : 2; simp)]
    congr 1
    erw [← CategoryTheory.Functor.map_comp F.rightDerivedFunctorPlus, reassoc_of% hu,
      ← pullFactors_id_hom_app, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have := congr_app key K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_inv_app,
    Category.comp_id, Functor.map_comp] at this
  simpa only [Functor.map_comp] using this

end Composition

end Normalisation

end WeilConjectures.Homological

namespace WeilConjectures.Etale

end WeilConjectures.Etale
end

end
