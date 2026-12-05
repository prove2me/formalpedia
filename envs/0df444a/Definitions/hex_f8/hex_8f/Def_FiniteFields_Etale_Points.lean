-- Prove2me | Definitions.hex_f8.hex_8f.Def_FiniteFields_Etale_Points
-- name    : FiniteFields_Etale_Points
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:51:43.380404+00:00
-- url     : https://prove2.me/theorems/f88f5458-098d-5c06-8dda-752a73a31c5b
-- title:
--   Geometric points of the small étale site of a scheme, and enough points
-- statement:
--   Let $S$ be a scheme and $s:\operatorname{Spec}\Omega\to S$ a geometric point ($\Omega$ separably closed).
--   - `geometricPointSmallEtale s`: the point of the étale topology of $S$ whose fibre functor sends an étale $U\to S$ to the set of lifts of $s$ to $U$; `geometricPointSmallEtale_fiber` gives the point of $U$ over $s$ underlying such a lift, and every point over the image of $s$ arises this way.
--   - These points form a conservative family (a morphism of sheaves that is an isomorphism on all these fibres is an isomorphism), and the small étale topology has enough points (instance `smallEtaleTopology_hasEnoughPoints`).
--   - Category-theoretic tools used for this: the functor `elementsPrecomp` between categories of elements, and essential smallness of categories of elements and of essential images (instances).
--
--   **Formalization Note.** This is a local copy of a construction that is in later versions of Mathlib (`Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean`), with the supporting declarations it needs; the pinned Mathlib does not contain it.
-- source:
--   Mathlib, file `Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean` (later version than the pinned one), reproduced locally. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.FieldTheory.SeparableClosure
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of the small étale site of a scheme, and enough points -/

open CategoryTheory Opposite

namespace FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry Limits MorphismProperty

universe u v w

namespace Backport

section Smallness

variable {C : Type u} [Category.{v} C]

/-- The functor `(F ⋙ G).Elements ⥤ G.Elements` induced by precomposition with `F`. -/
@[simps]
def elementsPrecomp {D : Type*} [Category D] (F : C ⥤ D) (G : D ⥤ Type w) :
    (F ⋙ G).Elements ⥤ G.Elements where
  obj x := G.elementsMk (F.obj x.fst) x.snd
  map f := ⟨F.map f.1, f.2⟩

/-- The category of elements of a functor out of an essentially small category is essentially small. -/
instance elementsEssentiallySmall {C : Type u} [Category.{v} C]
    (F : C ⥤ Type w) [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} F.Elements := by
  rw [essentiallySmall_iff_objectPropertyEssentiallySmall_top]
  obtain ⟨P, _, hP⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le' (⊤ : ObjectProperty C)
  refine ⟨fun x ↦ P x.1, ?_, fun y _ ↦ ?_⟩
  · exact small_of_surjective.{w} (α := Σ (Z : Subtype P), F.obj Z.1)
      (f := fun x ↦ ⟨F.elementsMk _ x.2, x.1.2⟩)
      (fun ⟨x, hx⟩ ↦ ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩)
  · obtain ⟨Z, hZ, ⟨e⟩⟩ := hP y.fst (by simp)
    exact ⟨F.elementsMk Z (F.map e.hom y.snd), hZ,
      ⟨CategoryOfElements.isoMk _ _ e rfl⟩⟩

theorem objectPropertyMapTop {C : Type*} {D : Type*} [Category C] [Category D]
    (F : C ⥤ D) : (⊤ : ObjectProperty C).map F = F.essImage := by
  ext Y
  constructor
  · rintro ⟨X, _, ⟨e⟩⟩
    exact ⟨X, ⟨e⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨X, by simp, ⟨e⟩⟩

/-- The essential image of a functor out of an essentially small category is essentially small. -/
instance essImageEssentiallySmall {C : Type u} {D : Type*} [Category.{v} C] [Category D]
    [EssentiallySmall.{w} C] (F : C ⥤ D) :
    ObjectProperty.EssentiallySmall.{w} F.essImage := by
  rw [← objectPropertyMapTop F]
  infer_instance

theorem initiallySmallOfEssentiallySmallWeaklyInitialObjectProperty
    {J : Type u} [Category.{v} J] [IsCofilteredOrEmpty J]
    (P : ObjectProperty J) [ObjectProperty.EssentiallySmall.{v} P]
    (hP : ∀ i, ∃ j, P j ∧ Nonempty (j ⟶ i)) : InitiallySmall.{v} J := by
  obtain ⟨Q, _, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le'.{v} P
  have : Small.{v} (show Set _ from Q) := by assumption
  refine initiallySmall_of_small_weakly_initial_set Q (fun i ↦ ?_)
  obtain ⟨j, hj, ⟨f⟩⟩ := hP i
  obtain ⟨k, hk, ⟨e⟩⟩ := hQ _ hj
  exact ⟨k, hk, ⟨e.inv ≫ f⟩⟩

end Smallness

namespace Scheme

variable {S : AlgebraicGeometry.Scheme.{u}}

theorem existsFacOfEtaleOfIsSepClosed {X S : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ S) [AlgebraicGeometry.Etale f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : AlgebraicGeometry.Spec (.of Ω) ⟶ S)
    (x : X) (hx : f x = s default) :
    ∃ (l : AlgebraicGeometry.Spec (.of Ω) ⟶ X), l ≫ f = s ∧ l default = x := by
  obtain ⟨⟨s, a⟩, rfl⟩ := (AlgebraicGeometry.Scheme.SpecToEquivOfField Ω S).symm.surjective s
  obtain rfl : f x = s := by simp [hx, AlgebraicGeometry.Scheme.SpecToEquivOfField]
  let m := (f.residueFieldMap x).hom
  dsimp at m
  algebraize [m, a.hom]
  let b : X.residueField x →ₐ[S.residueField (f x)] Ω := IsSepClosed.lift
  have : f.residueFieldMap x ≫ CommRingCat.ofHom b.toRingHom = a := by
    ext1
    exact b.comp_algebraMap
  refine ⟨AlgebraicGeometry.Spec.map (CommRingCat.ofHom b.toRingHom) ≫
      X.fromSpecResidueField x, ?_, ?_⟩
  · simp [AlgebraicGeometry.Scheme.SpecToEquivOfField, ← this]
    rfl
  · dsimp
    apply AlgebraicGeometry.Scheme.fromSpecResidueField_apply

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in

theorem ofArrowsMemSmallEtaleTopologyIff
    {X : AlgebraicGeometry.Scheme.{u}} {W : X.Etale} {ι : Type*}
    {Z : ι → X.Etale} (f : ∀ i, Z i ⟶ W) :
    Sieve.ofArrows _ f ∈ AlgebraicGeometry.Scheme.smallEtaleTopology _ _ ↔
      ⋃ i, Set.range (f i).left = .univ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    (AlgebraicGeometry.Scheme.mem_smallGrothendieckTopology _ _).2 ?_⟩
  · obtain ⟨U, _, _, hU⟩ :=
      (AlgebraicGeometry.Scheme.mem_smallGrothendieckTopology _ _).1 hf
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, ⟨v, rfl⟩⟩ :=
      ((AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff _).1 U.mem₀).1 y
    obtain ⟨_, b, _, ⟨j⟩, fac⟩ := hU _ _ ⟨i⟩
    replace fac : b.left ≫ (f j).left = U.f i :=
      (AlgebraicGeometry.Scheme.Etale.forget _ ⋙ CategoryTheory.Over.forget _).congr_map fac
    exact ⟨j, b.left v, by simp [← fac]⟩
  · have hw (w : W.left) : ∃ (i : ι), w ∈ Set.range (f i).left := by
      have := Set.mem_univ w
      simpa [← hf]
    choose i z hz using hw
    let V : AlgebraicGeometry.Scheme.Cover
        (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) W.left :=
      AlgebraicGeometry.Scheme.Cover.mkOfCovers W.left (fun w ↦ (Z (i w)).left)
        (fun w ↦ (f (i w)).left) (fun w ↦ ⟨_, _, hz w⟩)
        (fun w ↦ by
          letI : AlgebraicGeometry.Etale ((f (i w)).left ≫ W.hom) := by
            rw [MorphismProperty.Over.w]
            exact (Z (i w)).prop
          exact AlgebraicGeometry.Etale.of_comp (f (i w)).left W.hom)
    letI : AlgebraicGeometry.Scheme.Cover.Over X V :=
      { over w := ⟨(Z (i w)).hom⟩
        isOver_map w := by cat_disch }
    have (w : W.left) : AlgebraicGeometry.Etale (V.X w ↘ X) := (Z (i w)).prop
    refine ⟨V, inferInstance, inferInstance, ?_⟩
    rintro _ _ ⟨w⟩
    refine ⟨_, 𝟙 _, _, ⟨i w⟩, by cat_disch⟩

@[reassoc]
theorem fiberFac {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    f.fiberι y ≫ f = f.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y :=
  pullback.condition

end Scheme

end Backport

open AlgebraicGeometry.Scheme

variable {S : AlgebraicGeometry.Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : AlgebraicGeometry.Spec (.of Ω) ⟶ S)

local instance (S : AlgebraicGeometry.Scheme.{u}) : HasFiniteLimits S.Etale := by
  change HasFiniteLimits (MorphismProperty.Over @AlgebraicGeometry.Etale ⊤ S)
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

local instance (S : AlgebraicGeometry.Scheme.{u}) :
    PreservesFiniteLimits (AlgebraicGeometry.Scheme.Etale.forget S) := by
  change PreservesFiniteLimits
    (MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ S)
  infer_instance

local instance : IsCofiltered
    (AlgebraicGeometry.Scheme.Etale.forget S ⋙
      coyoneda.obj (op (Over.mk s))).Elements :=
  Functor.isCofiltered_elements _

/-- The point of the small étale topology of `S` given by a geometric point `s`: the fibre at `U` is the set of lifts of `s` to `U`. -/
noncomputable def geometricPointSmallEtale : (smallEtaleTopology S).Point where
  fiber := AlgebraicGeometry.Scheme.Etale.forget S ⋙ coyoneda.obj (op (Over.mk s))
  initiallySmall := by
    let P := (Backport.elementsPrecomp (AlgebraicGeometry.Scheme.AffineEtale.Spec S)
      (AlgebraicGeometry.Scheme.Etale.forget S ⋙
        coyoneda.obj (op (Over.mk s)))).essImage
    letI : ObjectProperty.EssentiallySmall.{u} P := by
      dsimp only [P]
      infer_instance
    refine Backport.initiallySmallOfEssentiallySmallWeaklyInitialObjectProperty P ?_
    rintro ⟨X, x⟩
    obtain ⟨y, hy, rfl⟩ := Over.homMk_surjective x
    dsimp at y hy
    obtain ⟨R, j, hjOpen, y', rfl⟩ : ∃ (R : CommRingCat)
        (j : AlgebraicGeometry.Spec (.of R) ⟶ X.left)
        (_ : IsOpenImmersion j) (y' : _ ⟶ _), y' ≫ j = y := by
      obtain ⟨R, j, hjOpen, hj, _⟩ :=
        AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset
          (x := y.base (default : AlgebraicGeometry.Spec (.of Ω))) (U := ⊤) (by simp)
      refine ⟨R, j, hjOpen, _, IsOpenImmersion.lift_fac j y ?_⟩
      rintro _ ⟨a, rfl⟩
      change AlgebraicGeometry.Spec (.of Ω) at a
      rwa [Subsingleton.elim a (default : AlgebraicGeometry.Spec (.of Ω))]
    letI : IsOpenImmersion j := hjOpen
    let hjEtale : AlgebraicGeometry.Etale j := by infer_instance
    let hXEtale : AlgebraicGeometry.Etale X.hom := smallEtaleObject_isEtale S X
    let hcomp : AlgebraicGeometry.Etale (j ≫ X.hom) :=
      MorphismProperty.comp_mem @AlgebraicGeometry.Etale j X.hom hjEtale hXEtale
    let A : AlgebraicGeometry.Scheme.AffineEtale S :=
      @AlgebraicGeometry.Scheme.AffineEtale.mk S R (j ≫ X.hom) hcomp
    let g : (AlgebraicGeometry.Scheme.AffineEtale.Spec S).obj A ⟶ X :=
      MorphismProperty.Over.homMk j (by rfl) (by simp)
    exact ⟨_,
      ⟨Functor.elementsMk _ A (Over.homMk y'), ⟨Iso.refl _⟩⟩,
      ⟨⟨g, by cat_disch⟩⟩⟩
  jointly_surjective {X} R hR φ := by
    obtain ⟨φ : AlgebraicGeometry.Spec (.of Ω) ⟶ X.left,
      rfl : φ ≫ X.hom = s, rfl⟩ := Over.homMk_surjective φ
    obtain ⟨𝒰, h, _, le⟩ :=
      (AlgebraicGeometry.Scheme.mem_smallGrothendieckTopology _ _).1 hR
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (φ default)
    obtain ⟨l, hl₁, hl₂⟩ := Backport.Scheme.existsFacOfEtaleOfIsSepClosed
      (𝒰.f i) φ _ hy
    have : 𝒰.f i ≫ X.hom = 𝒰.X i ↘ S :=
      HomIsOver.comp_over (f := 𝒰.f i) (S := S)
    exact ⟨(𝒰.X i).asOverProp S inferInstance,
      MorphismProperty.Over.homMk (𝒰.f i), le _ _ ⟨i⟩,
      Over.homMk l, by cat_disch⟩

variable {s₀ : S} (hs₀ : s default = s₀)

/-- The point of `X` over the base point determined by an element of the fibre of `geometricPointSmallEtale s` at `X`. -/
@[simps]
noncomputable def geometricPointSmallEtale_fiber {X : S.Etale}
    (t : (geometricPointSmallEtale s).fiber.obj X) : X.hom ⁻¹' {s₀} :=
  ⟨t.left (default : AlgebraicGeometry.Spec (.of Ω)), by
    change X.hom (t.left (default : AlgebraicGeometry.Spec (.of Ω))) = s₀
    rw [← hs₀]
    change (t.left ≫ X.hom) (default : AlgebraicGeometry.Spec (.of Ω)) =
      s (default : AlgebraicGeometry.Spec (.of Ω))
    exact congrArg
      (fun q : AlgebraicGeometry.Spec (.of Ω) ⟶ S ↦
        q (default : AlgebraicGeometry.Spec (.of Ω)))
      (CategoryTheory.Over.w t)⟩

set_option backward.isDefEq.respectTransparency false in
local instance {Y X : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.Etale f] (x : X) :
    AlgebraicGeometry.Etale (f.fiberToSpecResidueField x) := by
  dsimp [AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem geometricPointSmallEtale_fiber_surjective (X : S.Etale) :
    Function.Surjective (geometricPointSmallEtale_fiber s hs₀ (X := X)) := by
  intro y
  obtain ⟨y, rfl⟩ := (X.hom.fiberHomeo s₀).surjective y
  obtain ⟨⟨t, a⟩, rfl⟩ :=
    (AlgebraicGeometry.Scheme.SpecToEquivOfField Ω _).symm.surjective s
  obtain rfl : t = s₀ := by
    simp [AlgebraicGeometry.Scheme.SpecToEquivOfField, ← hs₀]
  obtain ⟨l, hl, rfl⟩ := Backport.Scheme.existsFacOfEtaleOfIsSepClosed
    (X.hom.fiberToSpecResidueField _) (AlgebraicGeometry.Spec.map a) y
      (by subsingleton)
  refine ⟨Over.homMk (l ≫ X.hom.fiberι t) ?_, rfl⟩
  change (l ≫ X.hom.fiberι t) ≫ X.hom =
    AlgebraicGeometry.Spec.map a ≫ S.fromSpecResidueField t
  rw [Category.assoc, Backport.Scheme.fiberFac]
  rw [← Category.assoc, hl]
  cases X.right
  rfl

set_option backward.isDefEq.respectTransparency false in

theorem isConservative_geometricPointSmallEtale
    {ι : Type*} {S : AlgebraicGeometry.Scheme.{u}}
    {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, AlgebraicGeometry.Spec (.of (Ω i)) ⟶ S)
    (hs : ⋃ i, Set.range (s i) = .univ) :
    (ObjectProperty.ofObj (fun i ↦ geometricPointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  .mk' (fun X R hR ↦ by
    obtain ⟨α, T, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Backport.Scheme.ofArrowsMemSmallEtaleTopologyIff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ : ∃ i, s i default = X.hom x := by
      have := Set.mem_univ (X.hom x)
      simp only [← hs, Functor.id_obj, Set.mem_iUnion, Set.mem_range] at this
      obtain ⟨i, y, hy⟩ := this
      obtain rfl := Subsingleton.elim y default
      exact ⟨i, hy⟩
    obtain ⟨x', hx'⟩ := geometricPointSmallEtale_fiber_surjective (s i) hi X ⟨x, by simp⟩
    rw [Subtype.ext_iff] at hx'
    simp only [Functor.id_obj, geometricPointSmallEtale_fiber_coe] at hx'
    subst hx'
    obtain ⟨W, g, ⟨Z, p, _, ⟨a⟩, rfl⟩, y, rfl⟩ := hR ⟨_, ⟨i⟩⟩ x'
    exact ⟨a, (geometricPointSmallEtale_fiber (s i) hi (y ≫ p.hom)).1, rfl⟩)

theorem isConservativeFamily_geometricPointSmallEtale (S : AlgebraicGeometry.Scheme.{u}) :
    (ObjectProperty.ofObj (fun (x : S) ↦ geometricPointSmallEtale
      ((AlgebraicGeometry.Scheme.SpecToEquivOfField
        (SeparableClosure (S.residueField x)) _).2
        ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) _)⟩))).IsConservativeFamilyOfPoints :=
  isConservative_geometricPointSmallEtale _ (by
    ext x
    simp only [Equiv.invFun_as_coe, Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, by simp [AlgebraicGeometry.Scheme.SpecToEquivOfField]⟩)

/-- The small étale topology of a scheme has enough points. -/
instance smallEtaleTopology_hasEnoughPoints (S : AlgebraicGeometry.Scheme.{u}) :
    GrothendieckTopology.HasEnoughPoints.{u}
      (AlgebraicGeometry.Scheme.smallEtaleTopology S) where
  exists_objectProperty :=
    ⟨_, inferInstance, isConservativeFamily_geometricPointSmallEtale S⟩

end FiniteFields.Etale


