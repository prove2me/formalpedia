-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.rho_nativeComposition_unit_on_complex
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:38:45.506535+00:00
-- url     : https://prove2.me/submissions/d7beba23-26d2-4aad-b02e-88e7c2c55b31

import Mathlib
import Theorems.hex_6b.hex_cc.Thm_WeilConjectures_TraceFormula_Additivity_gammaP_app_quotient
import Theorems.hex_d1.hex_f0.Thm_WeilConjectures_PoincareDuality_TraceFK_compositionIso_gamma_inverse_on_complex
import Theorems.hex_7d.hex_7f.Thm_WeilConjectures_PoincareDuality_TraceFK_derivedOfNatIso_unit_on_complex
import Theorems.hex_85.hex_6e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedCompositionNatIso_fac
import Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.rho_nativeComposition_unit_on_complex`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
    [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [P.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [P.PreservesInjectiveObjects]

/-- The derived composition and units -/
theorem _root_.solution
    (e : P ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    (P ⋙ G).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedOfNatIso e).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        (rho P e.inv).app (DerivedCategory.Plus.Q.obj L) =
      (P ⋙ G).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient A).obj L) ≫
        (rightDerivedCompositionNatIso P G).hom.app (DerivedCategory.Plus.Q.obj L) ≫
        G.rightDerivedFunctorPlus.map
          ((rightDerivedExactNatIso P).hom.app (DerivedCategory.Plus.Q.obj L)) := by
  let J := (HomotopyCategory.Plus.quotient A).obj L

  let a : DerivedCategory.Plus.Qh.obj ((P ⋙ G).mapHomotopyCategoryPlus.obj J) ⟶
      DerivedCategory.Plus.Qh.obj (H.mapHomotopyCategoryPlus.obj J) :=
    DerivedCategory.Plus.Q.map
      (ObjectProperty.homMk
        (X := (P ⋙ G).mapCochainComplexPlus.obj L)
        (Y := H.mapCochainComplexPlus.obj L)
        ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app L.obj))

  have he : (P ⋙ G).rightDerivedFunctorPlusUnit.app J ≫
      (rightDerivedOfNatIso e).hom.app (DerivedCategory.Plus.Qh.obj J) =
      a ≫ H.rightDerivedFunctorPlusUnit.app J :=
    derivedOfNatIso_unit_on_complex e L
  have hρ : H.rightDerivedFunctorPlusUnit.app J ≫
      (rho P e.inv).app (DerivedCategory.Plus.Qh.obj J) =
      DerivedCategory.Plus.Qh.map ((gammaP P e.inv).app J) ≫
        G.rightDerivedFunctorPlusUnit.app (P.mapHomotopyCategoryPlus.obj J) ≫
        G.rightDerivedFunctorPlus.map ((pullFactors P).inv.app J) :=
    (rho_fac P e.inv J).trans (rhoUnit_app P e.inv J)
  have hb : a ≫ DerivedCategory.Plus.Qh.map ((gammaP P e.inv).app J) =
      DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ G))).inv.app J) := by

    have hq := congrArg (fun f => a ≫ DerivedCategory.Plus.Qh.map f)
      (gammaP_app_quotient P e.inv L)
    exact hq.trans (compositionIso_gamma_inverse_on_complex P G H e L)
  have hc := rightDerivedCompositionNatIso_fac P G J
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id] at hc

  change (P ⋙ G).rightDerivedFunctorPlusUnit.app J ≫
      (rightDerivedOfNatIso e).hom.app (DerivedCategory.Plus.Qh.obj J) ≫
      (rho P e.inv).app (DerivedCategory.Plus.Qh.obj J) =
    (P ⋙ G).rightDerivedFunctorPlusUnit.app J ≫
      (rightDerivedCompositionNatIso P G).hom.app (DerivedCategory.Plus.Qh.obj J) ≫
      G.rightDerivedFunctorPlus.map
        ((rightDerivedExactNatIso P).hom.app (DerivedCategory.Plus.Qh.obj J))
  rw [reassoc_of% he, hρ]
  rw [reassoc_of% hb, reassoc_of% hc]
  rw [← CategoryTheory.Functor.map_comp, rightDerivedExactNatIso_unit P J] <;> rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end
