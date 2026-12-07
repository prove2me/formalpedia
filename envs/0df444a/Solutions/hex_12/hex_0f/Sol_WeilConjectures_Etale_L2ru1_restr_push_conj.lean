-- Prove2me | solution 1 for WeilConjectures.Etale.L2ru1.restr_push_conj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:50.874041+00:00
-- url     : https://prove2.me/submissions/1d8d3fe7-770b-4cea-9071-77d30dc53e98

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L2ru1.restr_push_conj`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale

open private FiniteFields.Etale.smallEtaleBaseChangeCompIso from Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality

namespace WeilConjectures.Etale.L2ru1

theorem conj_mapComp_pullbackComp (Pr : MorphismProperty Scheme.{0}) [Pr.IsStableUnderComposition]
    [Pr.IsStableUnderBaseChange] [Pr.HasPullbacks] {X T P : Scheme.{0}} (f : X ⟶ T) (g : T ⟶ P)
    (hf : Pr f) (hg : Pr g) :
    conjugateEquiv (MorphismProperty.Over.mapPullbackAdj Pr ⊤ (f ≫ g) (Pr.comp_mem _ _ hf hg) trivial)
        ((MorphismProperty.Over.mapPullbackAdj Pr ⊤ f hf trivial).comp
          (MorphismProperty.Over.mapPullbackAdj Pr ⊤ g hg trivial))
        (MorphismProperty.Over.mapComp (Q := ⊤) hf hg).inv =
      (MorphismProperty.Over.pullbackComp (P := Pr) (Q := ⊤) f g).hom := by
  ext A
  rw [conjugateEquiv_apply_app]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [MorphismProperty.Over.homMk, CategoryTheory.Over.homMk, CategoryTheory.CostructuredArrow.homMk, MorphismProperty.Comma.Hom.hom_mk]
    · simp [MorphismProperty.Over.homMk, CategoryTheory.Over.homMk, CategoryTheory.CostructuredArrow.homMk, MorphismProperty.Comma.Hom.hom_mk]
  · simp [MorphismProperty.Over.homMk, CategoryTheory.Over.homMk, CategoryTheory.CostructuredArrow.homMk, MorphismProperty.Comma.Hom.hom_mk]

section Abs

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  (J₁ : GrothendieckTopology C₁) (J₂ : GrothendieckTopology C₂) (J₃ : GrothendieckTopology C₃)
  (A : Type*) [Category* A]
  {F₁ : C₁ ⥤ C₂} {F₂ : C₂ ⥤ C₃} {F₃ : C₁ ⥤ C₃} {G₁ : C₂ ⥤ C₁} {G₂ : C₃ ⥤ C₂} {G₃ : C₃ ⥤ C₁}
  [F₁.IsContinuous J₁ J₂] [F₂.IsContinuous J₂ J₃] [F₃.IsContinuous J₁ J₃]
  [G₁.IsContinuous J₂ J₁] [G₂.IsContinuous J₃ J₂] [G₃.IsContinuous J₃ J₁]
  (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a₃ : F₃ ⊣ G₃)

theorem conj_sheafPushforward_comp (τ : F₃ ≅ F₁ ⋙ F₂) (σ : G₃ ≅ G₂ ⋙ G₁)
    (hσ : conjugateEquiv a₃ (a₁.comp a₂) τ.inv = σ.hom) :
    letI := Functor.isContinuous_comp F₁ F₂ J₁ J₂ J₃
    letI := Functor.isContinuous_comp G₂ G₁ J₃ J₂ J₁
    conjugateEquiv (a₃.sheafPushforwardContinuous (E := A) J₁ J₃)
        ((a₂.sheafPushforwardContinuous (E := A) J₂ J₃).comp (a₁.sheafPushforwardContinuous (E := A) J₁ J₂))
        (Functor.sheafPushforwardContinuousIso τ A J₁ J₃ ≪≫
          (Functor.sheafPushforwardContinuousComp F₁ F₂ A J₁ J₂ J₃).symm).inv =
      (Functor.sheafPushforwardContinuousComp' σ.symm A J₃ J₂ J₁).inv := by
  ext P U
  rw [conjugateEquiv_apply_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Adjunction.sheafPushforwardContinuous, Adjunction.comp_unit_app,
    Adjunction.whiskerLeft_unit_app_app, Functor.sheafPushforwardContinuousNatTrans_app_hom]
  simp [Adjunction.whiskerLeft, Functor.sheafPushforwardContinuous, Functor.sheafPushforwardContinuousComp]
  simp [← Functor.map_comp, ← op_comp]
  have hσ' : conjugateEquiv (a₁.comp a₂) a₃ τ.hom = σ.inv := by
    have e : conjugateIsoEquiv a₃ (a₁.comp a₂) τ.symm = σ := by
      ext1; rw [conjugateIsoEquiv_apply_hom]; exact hσ
    rw [← e, conjugateIsoEquiv_apply_inv]; rfl
  have h := congr_app hσ' (unop U)
  rw [conjugateEquiv_apply_app] at h
  simp only [Adjunction.comp_counit_app, Functor.comp_map] at h
  rw [← h, Functor.map_comp]
  rfl

end Abs

/-- The restriction and pushforward composition isomorphisms are conjugate -/
theorem _root_.solution {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P) [IsOpenImmersion t] :
    conjugateEquiv (restrAdj (v ≫ t)) ((restrAdj t).comp (restrAdj v)) (restrCompIso v t).inv =
      (smallEtalePushforwardComp v t).inv := by
  have hm : etaleMapCompIso v t = MorphismProperty.Over.mapComp (Q := ⊤) (P := @AlgebraicGeometry.Etale)
      (f := v) (g := t) inferInstance inferInstance := by
    ext W; rfl
  have hσ : conjugateEquiv (etaleMapAdj (v ≫ t)) ((etaleMapAdj v).comp (etaleMapAdj t))
      (etaleMapCompIso v t).inv = (FiniteFields.Etale.smallEtaleBaseChangeCompIso v t).hom := by
    rw [hm]
    exact conj_mapComp_pullbackComp (@AlgebraicGeometry.Etale) v t inferInstance inferInstance
  exact conj_sheafPushforward_comp _ _ _ _ (etaleMapAdj v) (etaleMapAdj t) (etaleMapAdj (v ≫ t))
    (etaleMapCompIso v t) (FiniteFields.Etale.smallEtaleBaseChangeCompIso v t) hσ

end WeilConjectures.Etale.L2ru1
end

end
