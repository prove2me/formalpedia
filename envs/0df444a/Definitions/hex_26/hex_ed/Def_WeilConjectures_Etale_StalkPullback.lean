-- Prove2me | Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
-- name    : WeilConjectures_Etale_StalkPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:43:22.395613+00:00
-- url     : https://prove2.me/theorems/26edf3f4-8ea6-488b-ad94-9a76c7c9a842
-- title:
--   Stalks of the inverse image at a geometric point
-- statement:
--   Let $f\colon Y\to X$ be a morphism of schemes and $s\colon\operatorname{Spec}\Omega\to Y$ a morphism from the spectrum of a separably closed field.
--
--   - For $V$ étale over $X$ there is a natural bijection between $X$-morphisms $\operatorname{Spec}\Omega\to V$ (over $f\circ s$) and $Y$-morphisms $\operatorname{Spec}\Omega\to V\times_XY$ (over $s$).
--   - Hence the point of the small étale site of $X$ defined by $f\circ s$ is isomorphic to the inverse image, under base change along $f$, of the point defined by $s$.
--   - Consequently $(f^*F)_s\cong F_{f\circ s}$, naturally in the abelian étale sheaf $F$ on $X$.
--
--   The bundle also contains the general facts used: isomorphic fibre functors give isomorphic points, and isomorphic points have isomorphic sheaf fibre functors; base change along $f$ is a representably flat, cover-preserving functor.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the inverse image at a geometric point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe w u

set_option backward.isDefEq.respectTransparency.types false

section General

variable {C : Type*} [Category* C]

/-- An isomorphism of functors to types induces an equivalence between their categories of elements. -/
instance elementsMap_isEquivalence {F G : C ⥤ Type w} (α : F ≅ G) :
    (CategoryOfElements.map α.hom).IsEquivalence where
  faithful := ⟨fun {_ _} f g h ↦
    CategoryOfElements.ext _ _ _ (congrArg (fun k ↦ k.1) h)⟩
  full := ⟨fun {t₁ t₂} g ↦ ⟨CategoryOfElements.homMk t₁ t₂ g.1 (by
    apply (α.app t₂.1).toEquiv.injective
    exact (NatTrans.naturality_apply α.hom g.1 t₁.2).trans g.2), rfl⟩⟩
  essSurj := ⟨fun y ↦ ⟨⟨y.1, α.inv.app y.1 y.2⟩, ⟨CategoryOfElements.isoMk _ _ (Iso.refl _)
    (by
      change G.map (𝟙 y.1) (α.hom.app y.1 (α.inv.app y.1 y.2)) = y.2
      simp)⟩⟩⟩

lemma initiallySmall_elements_of_iso {F G : C ⥤ Type w} (α : F ≅ G)
    [InitiallySmall.{w} F.Elements] : InitiallySmall.{w} G.Elements :=
  initiallySmall_of_initial_of_initiallySmall (CategoryOfElements.map α.hom)

variable {J : GrothendieckTopology C}

/-- Two points of a site whose fibre functors are isomorphic are isomorphic. -/
def pointIsoOfFiberIso (Φ₁ Φ₂ : J.Point.{w}) (α : Φ₁.fiber ≅ Φ₂.fiber) : Φ₁ ≅ Φ₂ where
  hom := ⟨α.inv⟩
  inv := ⟨α.hom⟩
  hom_inv_id := by ext : 1; exact α.hom_inv_id
  inv_hom_id := by ext : 1; exact α.inv_hom_id

variable {A : Type*} [Category* A] [HasColimitsOfSize.{w, w} A]

/-- Isomorphic points of a site have naturally isomorphic sheaf fibre functors. -/
def sheafFiberIsoOfIso {Φ₁ Φ₂ : J.Point.{w}} (e : Φ₁ ≅ Φ₂) :
    Φ₁.sheafFiber (A := A) ≅ Φ₂.sheafFiber where
  hom := e.inv.sheafFiber
  inv := e.hom.sheafFiber
  hom_inv_id := by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
    GrothendieckTopology.Point.Hom.sheafFiber_id]
  inv_hom_id := by rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
    GrothendieckTopology.Point.Hom.sheafFiber_id]

end General

section Etale

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y)

omit [IsSepClosed Ω] in
lemma comp_comp_eq_of_condition {T P V : Scheme.{u}} (a : T ⟶ P) (p : P ⟶ V) (q : P ⟶ Y)
    (v : V ⟶ X) (t : T ⟶ Y) (hc : p ≫ v = q ≫ f) (h : a ≫ q = t) :
    (a ≫ p) ≫ v = t ≫ f := by
  rw [Category.assoc, hc, ← Category.assoc, h]

omit [IsSepClosed Ω] in
lemma lift_comp_eq {T V V' : Scheme.{u}} (a : T ⟶ V) (gl : V ⟶ V') (vh : V ⟶ X) (vh' : V' ⟶ X)
    (t : T ⟶ Y) (h₁ : (a ≫ gl) ≫ vh' = t ≫ f) (h₂ : a ≫ vh = t ≫ f)
    (h₃ : (pullback.fst vh f ≫ gl) ≫ vh' = pullback.snd vh f ≫ f) :
    pullback.lift (a ≫ gl) t h₁ =
      pullback.lift a t h₂ ≫ pullback.lift (pullback.fst vh f ≫ gl) (pullback.snd vh f) h₃ := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

/-- For `V` étale over `X`, morphisms from `Spec Ω` to `V` over `s ≫ f` correspond to morphisms from `Spec Ω` to the base change of `V` over `s`. -/
def fiberCompEquiv (V : X.Etale) :
    (Over.mk (s ≫ f) ⟶ (Scheme.Etale.forget X).obj V) ≃
      (Over.mk s ⟶ (Scheme.Etale.forget Y).obj ((smallEtaleBaseChange f).obj V)) where
  toFun φ := Over.homMk (pullback.lift φ.left s (by simpa using Over.w φ))
    (pullback.lift_snd _ _ _)
  invFun ψ := Over.homMk (ψ.left ≫ pullback.fst V.hom f) (by
    have h : ψ.left ≫ pullback.snd V.hom f = s := Over.w ψ
    exact comp_comp_eq_of_condition _ _ _ _ _ _ pullback.condition h)
  left_inv φ := by
    ext
    exact pullback.lift_fst _ _ _
  right_inv ψ := by
    ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w ψ).symm

/-- The fibre functor of the point `s ≫ f` of `X` is base change along `f` followed by the fibre functor of the point `s` of `Y`. -/
def fiberCompIso :
    (Scheme.pointSmallEtale (s ≫ f)).fiber ≅
      smallEtaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber :=
  NatIso.ofComponents (fun V ↦ (fiberCompEquiv f s V).toIso) (by
    intro V V' g
    ext φ
    apply Over.OverMorphism.ext
    exact lift_comp_eq f _ _ _ _ _ _ _ _)

instance representablyFlat_smallEtaleBaseChange : RepresentablyFlat (smallEtaleBaseChange f) := by
  have : HasFiniteLimits (SmallEtaleSite X) := by
    change HasFiniteLimits (MorphismProperty.Over @AlgebraicGeometry.Etale ⊤ X)
    infer_instance
  exact flat_of_preservesFiniteLimits _

lemma smallEtaleBaseChange_coverPreserving :
    CoverPreserving (smallEtaleSiteTopology X) (smallEtaleSiteTopology Y)
      (smallEtaleBaseChange f) :=
  Functor.isContinuous_iff_coverPreserving.1 inferInstance

instance initiallySmall_elements_smallEtaleBaseChange_comp_fiber : InitiallySmall.{u} (smallEtaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber).Elements :=
  initiallySmall_elements_of_iso (fiberCompIso f s)

/-- The point of the small étale site of `X` defined by `s ≫ f` is the inverse image of the point of `Y` defined by `s`. -/
def pointSmallEtaleCompIso :
    (Scheme.pointSmallEtale s).comap (smallEtaleBaseChange f)
      (smallEtaleBaseChange_coverPreserving f) ≅ Scheme.pointSmallEtale (s ≫ f) :=
  pointIsoOfFiberIso _ _ (fiberCompIso f s).symm

/-- The stalk at `s ≫ f` is the stalk at `s` of the inverse image: `(f^* F)_s ≅ F_{f ∘ s}`, naturally in `F`. -/
def sheafFiberPullbackIso :
    (Scheme.pointSmallEtale (s ≫ f)).sheafFiber (A := Ab.{u + 1}) ≅
      smallEtalePullback f ⋙ (Scheme.pointSmallEtale s).sheafFiber :=
  (sheafFiberIsoOfIso (pointSmallEtaleCompIso f s)).symm ≪≫
    GrothendieckTopology.Point.sheafFiberComapIso _ _ _ _

end Etale

end WeilConjectures.Etale


