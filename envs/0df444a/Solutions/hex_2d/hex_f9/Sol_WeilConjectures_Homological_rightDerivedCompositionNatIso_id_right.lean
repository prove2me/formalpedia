-- Prove2me | solution 1 for WeilConjectures.Homological.rightDerivedCompositionNatIso_id_right
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:27.261159+00:00
-- url     : https://prove2.me/submissions/beebaf2c-163a-4603-8d8b-27bf977e803a

import Mathlib
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Theorems.hex_e3.hex_e4.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedOfNatIso_fac_app
import Theorems.hex_5e.hex_6f.Thm_WeilConjectures_Homological_pullFactors_id_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.rightDerivedCompositionNatIso_id_right`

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

open WeilConjectures.Etale.DerivedPushCocycle (rightDerivedOfNatIso_fac_app rightDerivedCompositionNatIso_fac_app_assoc mapHomotopyCategoryPlusCompIso_inv_app_quotient mapHomotopyCategoryPlusIso_hom_app_quotient)

/-- Normalization of the composition of right derived functors on the right -/
theorem _root_.solution (F : A ⥤ B) [F.Additive]
    [F.PreservesInjectiveObjects] (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIso F (𝟭 B)).hom.app K ≫
        (rightDerivedExactNatIso (𝟭 B)).hom.app (F.rightDerivedFunctorPlus.obj K) ≫
        (ppId B).hom.app (F.rightDerivedFunctorPlus.obj K) =
      (rightDerivedOfNatIso (Functor.rightUnitor F)).hom.app K := by
  have key : (rightDerivedCompositionNatIso F (𝟭 B)).hom ≫
      Functor.whiskerLeft F.rightDerivedFunctorPlus
        ((rightDerivedExactNatIso (𝟭 B)).hom ≫ (ppId B).hom) =
      (rightDerivedOfNatIso (Functor.rightUnitor F)).hom ≫ (Functor.rightUnitor _).inv := by
    refine Functor.rightDerived_ext _ (F ⋙ 𝟭 B).rightDerivedFunctorPlusUnit
      (HomotopyCategory.Plus.quasiIso A) _ _ _ ?_
    refine NatTrans.ext (funext fun J ↦ ?_)
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective J
    have hu := rightDerivedExactNatIso_unit (𝟭 B)
      (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj L))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app,
      Category.comp_id, Functor.comp_obj]
    rw [rightDerivedCompositionNatIso_fac_app_assoc, rightDerivedOfNatIso_fac_app]
    erw [(rightDerivedExactNatIso (𝟭 B)).hom.naturality_assoc, (ppId B).hom.naturality,
      reassoc_of% hu, ← pullFactors_id_hom_app, Iso.inv_hom_id_app_assoc]
    congr 1
    rw [mapHomotopyCategoryPlusCompIso_inv_app_quotient, mapHomotopyCategoryPlusIso_hom_app_quotient]
    congr 2
  have := congr_app key K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app,
    Category.comp_id] at this
  exact this

end Composition

end Normalisation

end WeilConjectures.Homological

namespace WeilConjectures.Etale

end WeilConjectures.Etale
end

end
