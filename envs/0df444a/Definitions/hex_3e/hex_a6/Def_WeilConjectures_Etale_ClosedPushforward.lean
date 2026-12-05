-- Prove2me | Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
-- name    : WeilConjectures_Etale_ClosedPushforward
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:49:08.761775+00:00
-- url     : https://prove2.me/theorems/3ea63bc1-8421-4898-a5a4-44bfbf113aee
-- title:
--   Stalks of the direct image along a closed immersion
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes and $\bar z$ a geometric point of $Z$.
--
--   - The functor $(V,x)\mapsto(V\times_XZ,x)$, from étale neighbourhoods of $i\circ\bar z$ in $X$ to étale neighbourhoods of $\bar z$ in $Z$, is initial. This rests on the lifting of étale neighbourhoods along a closed immersion.
--   - Hence the comparison map $(i_*G)_{i\circ\bar z}\to G_{\bar z}$ is an isomorphism for every abelian étale sheaf $G$ on $Z$.
--   - The counit $i^*i_*\to\mathrm{id}$ is an isomorphism.
--
--   The last two statements are registered as instances.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 46.3 (tag 04FX), p. 68, and Proposition 46.4 (tag 04CA), p. 69. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the direct image along a closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{u}} (i : Z ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ Z)

/-- The functor from étale neighbourhoods of the image point in `X` to étale neighbourhoods of the geometric point in `Z`, given by base change along the closed immersion. -/
@[simps]
def elementsBaseChange :
    (smallEtaleBaseChange i ⋙ (Scheme.pointSmallEtale z).fiber).Elements ⥤
      (Scheme.pointSmallEtale z).fiber.Elements where
  obj t := ⟨(smallEtaleBaseChange i).obj t.1, t.2⟩
  map {t₁ t₂} g := ⟨(smallEtaleBaseChange i).map g.1, g.2⟩

variable [IsClosedImmersion i]

omit [IsSepClosed Ω] in
lemma range_subset_of_default {T : Scheme.{u}} (f : Spec (.of Ω) ⟶ T) {U : Set T}
    (h : f default ∈ U) : Set.range f ⊆ U := by
  rintro _ ⟨x, rfl⟩
  rwa [Subsingleton.elim x default]

lemma elementsBaseChange_exists (d : (Scheme.pointSmallEtale z).fiber.Elements) :
    ∃ c, Nonempty ((elementsBaseChange i z).obj c ⟶ d) := by
  obtain ⟨W, ψ⟩ := d
  let ψl : Spec (.of Ω) ⟶ W.left := ψ.left
  obtain ⟨V, a, ha, haW, hw⟩ := exists_etale_pullback_openImmersion i W (ψl default)
  let ψ' := IsOpenImmersion.lift a ψl (range_subset_of_default _ hw)
  have hψ' : ψ' ≫ a = ψl := IsOpenImmersion.lift_fac _ _ _
  have hψs : ψ' ≫ pullback.snd V.hom i = z := by
    rw [← haW, ← Category.assoc, hψ']
    exact Over.w ψ
  refine ⟨⟨V, Over.homMk ψ' hψs⟩, ⟨⟨MorphismProperty.Over.homMk a haW trivial, ?_⟩⟩⟩
  apply Over.OverMorphism.ext
  exact hψ'

omit [IsClosedImmersion i] in
lemma lift_comp_lift_eq {T B B' : Scheme.{u}} (v : B ⟶ X) (v' : B' ⟶ X) (tl : B' ⟶ B)
    (_htl : tl ≫ v = v') (φ' : T ⟶ B') (zz : T ⟶ Z) (h : φ' ≫ v' = zz ≫ i)
    (h' : (pullback.fst v' i ≫ tl) ≫ v = pullback.snd v' i ≫ i) (xl : T ⟶ pullback v i)
    (hφ' : φ' ≫ tl = xl ≫ pullback.fst v i) (hx : xl ≫ pullback.snd v i = zz) :
    pullback.lift φ' zz h ≫ pullback.lift (pullback.fst v' i ≫ tl) (pullback.snd v' i) h' = xl := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    exact hφ'
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hx]

omit [IsClosedImmersion i] [IsSepClosed Ω] in
lemma comp_eq_of_eq {A B C : Scheme.{u}} {L M : A ⟶ B} {a b : B ⟶ C} (e : L = M)
    (h : M ≫ a = M ≫ b) : L ≫ a = L ≫ b := by
  rw [e]; exact h

omit [IsClosedImmersion i] in
lemma lift_eq_map {B B' : Scheme.{u}} (v : B ⟶ X) (v' : B' ⟶ X) (tl : B' ⟶ B)
    (htl : v' = tl ≫ v)
    (h' : (pullback.fst v' i ≫ tl) ≫ v = pullback.snd v' i ≫ i) :
    pullback.lift (pullback.fst v' i ≫ tl) (pullback.snd v' i) h' =
      pullback.map v' i v i tl (𝟙 Z) (𝟙 X) (by rw [htl, Category.comp_id]) (by simp) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullback.lift_fst]
  · rw [pullback.lift_snd, pullback.lift_snd, Category.comp_id]

lemma elementsBaseChange_eq {d : (Scheme.pointSmallEtale z).fiber.Elements}
    {c : (smallEtaleBaseChange i ⋙ (Scheme.pointSmallEtale z).fiber).Elements}
    (s s' : (elementsBaseChange i z).obj c ⟶ d) :
    ∃ (c' : (smallEtaleBaseChange i ⋙ (Scheme.pointSmallEtale z).fiber).Elements)
      (t : c' ⟶ c), (elementsBaseChange i z).map t ≫ s = (elementsBaseChange i z).map t ≫ s' := by
  obtain ⟨V, x⟩ := c
  obtain ⟨W, ψ⟩ := d
  let xl : Spec (.of Ω) ⟶ pullback V.hom i := x.left
  have hx : xl ≫ pullback.snd V.hom i = z := Over.w x
  have hs : xl ≫ s.1.left = xl ≫ s'.1.left := by
    have h₁ := congrArg (fun k ↦ k.left) s.2
    have h₂ := congrArg (fun k ↦ k.left) s'.2
    exact h₁.trans h₂.symm
  obtain ⟨O, hO, hOeq⟩ := exists_open_eq_of_comp_eq i W.hom V.hom s.1.left s'.1.left
    (MorphismProperty.Over.w s.1) (MorphismProperty.Over.w s'.1) xl hs
  have hOe : Etale (O.ι ≫ V.hom) := by
    have := V.prop; infer_instance
  let V' : X.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ V.hom) hOe
  let t : V' ⟶ V := MorphismProperty.Over.homMk O.ι rfl trivial
  let φ' := IsOpenImmersion.lift O.ι (xl ≫ pullback.fst V.hom i) (by
    rw [Scheme.Opens.range_ι]; exact hO)
  have hφ' : φ' ≫ O.ι = xl ≫ pullback.fst V.hom i := IsOpenImmersion.lift_fac _ _ _
  let ψ'' : Spec (.of Ω) ⟶ pullback V'.hom i := pullback.lift φ' z (by
    change φ' ≫ O.ι ≫ V.hom = z ≫ i
    rw [← Category.assoc, hφ', Category.assoc, pullback.condition, ← Category.assoc, hx])
  have hψ''t : ψ'' ≫ ((smallEtaleBaseChange i).map t).left = xl :=
    lift_comp_lift_eq i V.hom V'.hom O.ι rfl φ' z _ _ xl hφ' hx
  refine ⟨⟨V', Over.homMk ψ'' (pullback.lift_snd _ _ _)⟩, ⟨t, ?_⟩, ?_⟩
  · apply Over.OverMorphism.ext
    exact hψ''t
  · apply CategoryOfElements.ext
    apply MorphismProperty.Over.Hom.ext
    change ((smallEtaleBaseChange i).map t).left ≫ s.1.left =
      ((smallEtaleBaseChange i).map t).left ≫ s'.1.left
    have e := lift_eq_map i V.hom V'.hom O.ι rfl
      (by rw [Category.assoc]; exact pullback.condition)
    exact comp_eq_of_eq e hOeq

instance isCofiltered_elements_smallEtaleBaseChange_comp_fiber : IsCofiltered (smallEtaleBaseChange i ⋙ (Scheme.pointSmallEtale z).fiber).Elements :=
  inferInstanceAs (IsCofiltered ((Scheme.pointSmallEtale z).comap (smallEtaleBaseChange i)
    (smallEtaleBaseChange_coverPreserving i)).fiber.Elements)

/-- Base change along a closed immersion is an initial functor between categories of étale neighbourhoods of a geometric point. -/
instance initial_elementsBaseChange : (elementsBaseChange i z).Initial :=
  Functor.initial_of_exists_of_isCofiltered _ (elementsBaseChange_exists i z)
    (fun s s' ↦ elementsBaseChange_eq i z s s')

omit [IsClosedImmersion i] in
lemma unit_hom_app_π {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (Φ : J.Point.{u}) {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
    (F : Sheaf J A) (Y : C) (y : Φ.fiber.obj Y) :
    (Φ.skyscraperSheafAdjunction.unit.app F).hom.app (op Y) ≫ Pi.π _ y =
      Φ.toPresheafFiber Y y F.obj := by
  have h : (Φ.skyscraperSheafAdjunction.unit.app F).hom =
      Φ.skyscraperPresheafHomEquiv (𝟙 _) := by
    rw [← Adjunction.homEquiv_id]
    exact Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 _)
  rw [h]
  exact (Φ.skyscraperPresheafHomEquiv_app_π (𝟙 _) Y y).trans (Category.comp_id _)

omit [IsClosedImmersion i] in
lemma toPresheafFiber_homEquiv_symm {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (Φ : J.Point.{u}) {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
    (F : Sheaf J A) (M : A) (f : F ⟶ Φ.skyscraperSheaf M) (Y : C) (y : Φ.fiber.obj Y) :
    Φ.toPresheafFiber Y y F.obj ≫ (Φ.skyscraperSheafAdjunction.homEquiv F M).symm f =
      f.hom.app (op Y) ≫ Pi.π _ y := by
  have h : (Φ.skyscraperSheafAdjunction.homEquiv F M).symm f =
      Φ.skyscraperPresheafHomEquiv.symm f.hom :=
    Φ.skyscraperSheafAdjunction_homEquiv_symm_apply f
  rw [h]
  exact Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm f.hom Y y

/-- The point of the small étale site of `X` that is the image of a geometric point of `Z` under base change along `i`. -/
abbrev compPt : (smallEtaleSiteTopology X).Point.{u} :=
  (Scheme.pointSmallEtale z).comap (smallEtaleBaseChange i) (smallEtaleBaseChange_coverPreserving i)

/-- The comparison map from the stalk of `i_* G` at the image point to the stalk of `G` at a geometric point of `Z`. -/
def pushforwardFiberComparison (G : SmallEtaleAbelianSheaf Z) :
    (compPt i z).presheafFiber.obj ((smallEtalePushforward i).obj G).obj ⟶
      (Scheme.pointSmallEtale z).presheafFiber.obj G.obj :=
  colimit.pre ((CategoryOfElements.π (Scheme.pointSmallEtale z).fiber).op ⋙ G.obj)
    (elementsBaseChange i z).op

/-- For a closed immersion `i`, the comparison from the stalk of `i_* G` to the stalk of `G` is an isomorphism. -/
instance isIso_pushforwardFiberComparison (G : SmallEtaleAbelianSheaf Z) :
    IsIso (pushforwardFiberComparison i z G) := by
  have : (elementsBaseChange i z).op.Final := inferInstance
  have : HasColimit ((CategoryOfElements.π (Scheme.pointSmallEtale z).fiber).op ⋙ G.obj) :=
    inferInstance
  exact Functor.Final.colimit_pre_isIso (elementsBaseChange i z).op

omit [IsClosedImmersion i] in
lemma toPresheafFiber_pushforwardFiberComparison (G : SmallEtaleAbelianSheaf Z) (V : X.Etale)
    (x : (compPt i z).fiber.obj V) :
    (compPt i z).toPresheafFiber V x ((smallEtalePushforward i).obj G).obj ≫
      pushforwardFiberComparison i z G =
        (Scheme.pointSmallEtale z).toPresheafFiber ((smallEtaleBaseChange i).obj V) x G.obj :=
  colimit.ι_pre ((CategoryOfElements.π (Scheme.pointSmallEtale z).fiber).op ⋙ G.obj)
    (elementsBaseChange i z).op (op ⟨V, x⟩)

lemma isIso_sheafFiber_counit (G : SmallEtaleAbelianSheaf Z) :
    IsIso ((Scheme.pointSmallEtale z).sheafFiber (A := Ab.{u + 1}).map
      ((smallEtalePullbackPushforwardAdjunction i).counit.app G)) := by
  have key := conjugate_app_comp_map_counit (smallEtalePullbackPushforwardAdjunction i)
    ((Scheme.pointSmallEtale z).skyscraperSheafAdjunction (A := Ab.{u + 1}))
    ((compPt i z).skyscraperSheafAdjunction (A := Ab.{u + 1}))
    ((Scheme.pointSmallEtale z).skyscraperSheafFunctorCompSheafPushforwardContinuous
      (smallEtaleBaseChange i) (smallEtaleBaseChange_coverPreserving i) Ab.{u + 1}).hom G
  have hκ : ((compPt i z).skyscraperSheafAdjunction.homEquiv _ _).symm
      ((smallEtalePushforward i).map
        ((Scheme.pointSmallEtale z).skyscraperSheafAdjunction.unit.app G) ≫
        ((Scheme.pointSmallEtale z).skyscraperSheafFunctorCompSheafPushforwardContinuous
          (smallEtaleBaseChange i) (smallEtaleBaseChange_coverPreserving i)
            Ab.{u + 1}).hom.app _) = pushforwardFiberComparison i z G := by
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    intro V x
    refine (toPresheafFiber_homEquiv_symm (compPt i z) _ _ _ V x).trans
      (Eq.trans ?_ (toPresheafFiber_pushforwardFiberComparison i z G V x).symm)
    have hu : ∀ (W : Z.Etale) (y : (Scheme.pointSmallEtale z).fiber.obj W),
        ((Scheme.pointSmallEtale z).skyscraperSheafAdjunction.unit.app G).hom.app (op W) ≫
          Pi.π _ y = (Scheme.pointSmallEtale z).toPresheafFiber W y G.obj :=
      fun W y ↦ unit_hom_app_π _ G W y
    refine Eq.trans ?_ (hu _ x)
    simp [GrothendieckTopology.Point.skyscraperSheafFunctorCompSheafPushforwardContinuous]
    rfl
  rw [hκ] at key
  have : IsIso (((conjugateEquiv ((smallEtalePullbackPushforwardAdjunction i).comp
      (Scheme.pointSmallEtale z).skyscraperSheafAdjunction)
      (compPt i z).skyscraperSheafAdjunction).symm
      ((Scheme.pointSmallEtale z).skyscraperSheafFunctorCompSheafPushforwardContinuous
        (smallEtaleBaseChange i) (smallEtaleBaseChange_coverPreserving i) Ab.{u + 1}).hom).app
      ((smallEtalePushforward i).obj G)) := by
    infer_instance
  have h2 : IsIso (((conjugateEquiv ((smallEtalePullbackPushforwardAdjunction i).comp
      (Scheme.pointSmallEtale z).skyscraperSheafAdjunction)
      (compPt i z).skyscraperSheafAdjunction).symm
      ((Scheme.pointSmallEtale z).skyscraperSheafFunctorCompSheafPushforwardContinuous
        (smallEtaleBaseChange i) (smallEtaleBaseChange_coverPreserving i) Ab.{u + 1}).hom).app
      ((smallEtalePushforward i).obj G) ≫ (Scheme.pointSmallEtale z).sheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction i).counit.app G)) := by
    rw [key]; exact isIso_pushforwardFiberComparison i z G
  exact IsIso.of_isIso_comp_left (((conjugateEquiv ((smallEtalePullbackPushforwardAdjunction i).comp
      (Scheme.pointSmallEtale z).skyscraperSheafAdjunction)
      (compPt i z).skyscraperSheafAdjunction).symm
      ((Scheme.pointSmallEtale z).skyscraperSheafFunctorCompSheafPushforwardContinuous
        (smallEtaleBaseChange i) (smallEtaleBaseChange_coverPreserving i) Ab.{u + 1}).hom).app
      ((smallEtalePushforward i).obj G)) _

end WeilConjectures.Etale

namespace WeilConjectures.Etale

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u'

lemma isIso_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} (f : A ⟶ B) : IsIso (F.map f) ↔ IsIso (G.map f) := by
  constructor <;> intro h
  · rw [← NatIso.naturality_1 e f]; infer_instance
  · rw [← NatIso.naturality_2 e f]; infer_instance

variable {Z X : Scheme.{u'}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- For a closed immersion `i`, the counit `i^* i_* ⟶ 𝟭` on abelian étale sheaves is an isomorphism. -/
instance isIso_counit_closedImmersion :
    IsIso (smallEtalePullbackPushforwardAdjunction i).counit := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : Z ↦ geomPt Z t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, geomPt_default Z t⟩)
  have hG : ∀ G, IsIso ((smallEtalePullbackPushforwardAdjunction i).counit.app G) := by
    intro G
    have key : ∀ Φ : (ObjectProperty.ofObj (fun t : Z ↦
        Point.ulift.{u', u' + 1} (Scheme.pointSmallEtale (geomPt Z t)))).FullSubcategory,
        IsIso (Φ.obj.sheafFiber (A := Ab.{u' + 1}).map
          ((smallEtalePullbackPushforwardAdjunction i).counit.app G)) := by
      rintro ⟨_, ⟨t⟩⟩
      change IsIso ((Point.ulift.{u', u' + 1} (Scheme.pointSmallEtale (geomPt Z t))).sheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction i).counit.app G))
      rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
      exact isIso_sheafFiber_counit i (geomPt Z t) G
    exact (hP.jointlyReflectIsomorphisms Ab.{u' + 1}).isIso _
  exact NatIso.isIso_of_isIso_app _

end WeilConjectures.Etale


