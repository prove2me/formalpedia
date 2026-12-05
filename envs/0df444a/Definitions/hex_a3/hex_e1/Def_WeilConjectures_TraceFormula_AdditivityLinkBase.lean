-- Prove2me | Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase
-- name    : WeilConjectures_TraceFormula_AdditivityLinkBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:37.777312+00:00
-- url     : https://prove2.me/theorems/a3e1fb15-d7e3-57f6-9f46-c730bf9d9e92
-- title:
--   Base change morphism for a commutative square of closed immersions
-- statement:
--   For a commutative square $i_2\circ\ldots$: $\sigma:Y\to X$, $i:Z\to X$, $i_2:Z_2\to Y$, $\tau:Z_2\to Z$ with $i_2\circ\sigma=\tau\circ i$ (composition written diagrammatically in Lean):
--   - `pullbackCongr`: pullback functors along equal morphisms are isomorphic;
--   - `sqPullIso`: $\tau^*i^*\cong i_2^*\sigma^*$;
--   - `baseChangeSq`: the base change transformation $\sigma^*i_*\to i_{2*}\tau^*$ (`baseChangeSq_app`);
--   - `unitI`: the unit $F\to i_*i^*F$, and `pullback_unit_baseChangeSq`, its compatibility with the base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_c1.Def_WeilConjectures_TraceFormula_AdditivityLinkTheta

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change morphism for a commutative square of closed immersions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

/-- Pullback functors along equal morphisms are isomorphic. -/
def pullbackCongr {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g) :
    smallEtalePullback f ≅ smallEtalePullback g :=
  eqToIso (by rw [h])

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) (σ : Y ⟶ X) (i₂ : Z₂ ⟶ Y) (τ : Z₂ ⟶ Z)
  (hsq : i₂ ≫ σ = τ ≫ i)

/-- The isomorphism `τ^* i^* ≅ i₂^* σ^*` of pullback functors for a commutative square. -/
def sqPullIso : smallEtalePullback i ⋙ smallEtalePullback τ ≅
    smallEtalePullback σ ⋙ smallEtalePullback i₂ :=
  (smallEtalePullbackComp τ i).symm ≪≫ pullbackCongr hsq.symm ≪≫ smallEtalePullbackComp i₂ σ

/-- The base change natural transformation `σ^* i_* ⟶ i₂_* τ^*` for a commutative square. -/
def baseChangeSq : smallEtalePushforward i ⋙ smallEtalePullback σ ⟶
    smallEtalePullback τ ⋙ smallEtalePushforward i₂ where
  app G := (smallEtalePullbackPushforwardAdjunction i₂).unit.app
      ((smallEtalePullback σ).obj ((smallEtalePushforward i).obj G)) ≫
    (smallEtalePushforward i₂).map ((sqPullIso i σ i₂ τ hsq).inv.app
      ((smallEtalePushforward i).obj G) ≫
        (smallEtalePullback τ).map ((smallEtalePullbackPushforwardAdjunction i).counit.app G))
  naturality G G' f := by
    have h₁ := (smallEtalePullbackPushforwardAdjunction i₂).unit.naturality
      ((smallEtalePullback σ).map ((smallEtalePushforward i).map f))
    have h₂ := (sqPullIso i σ i₂ τ hsq).inv.naturality ((smallEtalePushforward i).map f)
    have h₃ := (smallEtalePullbackPushforwardAdjunction i).counit.naturality f
    simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃ ⊢
    rw [reassoc_of% h₁, Category.assoc, ← Functor.map_comp]
    congr 2
    rw [reassoc_of% h₂, ← Functor.map_comp, h₃]
    simp only [Functor.map_comp, Category.assoc]

lemma baseChangeSq_app (G : SmallEtaleAbelianSheaf Z) :
    (baseChangeSq i σ i₂ τ hsq).app G = (smallEtalePullbackPushforwardAdjunction i₂).unit.app
      ((smallEtalePullback σ).obj ((smallEtalePushforward i).obj G)) ≫
    (smallEtalePushforward i₂).map ((sqPullIso i σ i₂ τ hsq).inv.app
      ((smallEtalePushforward i).obj G) ≫
        (smallEtalePullback τ).map ((smallEtalePullbackPushforwardAdjunction i).counit.app G)) :=
  rfl

/-- The unit `F ⟶ i_* i^* F` of the pullback–pushforward adjunction. -/
def unitI (F : SmallEtaleAbelianSheaf X) :
    F ⟶ (smallEtalePushforward i).obj ((smallEtalePullback i).obj F) :=
  (smallEtalePullbackPushforwardAdjunction i).unit.app F

lemma isoInv_naturality {A B : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf Z₂} (e : A ≅ B)
    {F G : SmallEtaleAbelianSheaf X} (x : F ⟶ G) : B.map x ≫ e.inv.app G = e.inv.app F ≫ A.map x :=
  e.inv.naturality x

lemma pullback_unit_baseChangeSq (F : SmallEtaleAbelianSheaf X) :
    (smallEtalePullback σ).map (unitI i F) ≫
        (baseChangeSq i σ i₂ τ hsq).app ((smallEtalePullback i).obj F) =
      (smallEtalePullbackPushforwardAdjunction i₂).unit.app ((smallEtalePullback σ).obj F) ≫
        (smallEtalePushforward i₂).map ((sqPullIso i σ i₂ τ hsq).inv.app F) := by
  have h₁ : (smallEtalePullback σ).map (unitI i F) ≫
      (smallEtalePullbackPushforwardAdjunction i₂).unit.app ((smallEtalePullback σ).obj
        ((smallEtalePushforward i).obj ((smallEtalePullback i).obj F))) =
      (smallEtalePullbackPushforwardAdjunction i₂).unit.app ((smallEtalePullback σ).obj F) ≫
        (smallEtalePushforward i₂).map ((smallEtalePullback i₂).map ((smallEtalePullback σ).map
          (unitI i F))) :=
    (smallEtalePullbackPushforwardAdjunction i₂).unit.naturality _
  have h₂ : (smallEtalePullback i₂).map ((smallEtalePullback σ).map (unitI i F)) ≫
      (sqPullIso i σ i₂ τ hsq).inv.app
        ((smallEtalePushforward i).obj ((smallEtalePullback i).obj F)) =
      (sqPullIso i σ i₂ τ hsq).inv.app F ≫
        (smallEtalePullback τ).map ((smallEtalePullback i).map (unitI i F)) :=
    isoInv_naturality (sqPullIso i σ i₂ τ hsq) (unitI i F)
  have h₃ : (smallEtalePullback i).map (unitI i F) ≫
      (smallEtalePullbackPushforwardAdjunction i).counit.app ((smallEtalePullback i).obj F) = 𝟙 _ :=
    (smallEtalePullbackPushforwardAdjunction i).left_triangle_components F
  rw [baseChangeSq_app, reassoc_of% h₁, ← Functor.map_comp, reassoc_of% h₂, ← Functor.map_comp, h₃]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity


