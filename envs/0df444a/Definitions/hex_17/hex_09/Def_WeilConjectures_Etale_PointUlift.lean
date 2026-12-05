-- Prove2me | Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
-- name    : WeilConjectures_Etale_PointUlift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:43:57.127351+00:00
-- url     : https://prove2.me/theorems/170979c2-090f-5dfb-bfad-b0b68915fbfa
-- title:
--   Universe lift of a point of a site
-- statement:
--   Let $(C,J)$ be a site and $\Phi$ a point of it, in the sense of Mathlib's `GrothendieckTopology.Point`: a fibre functor $C\to\mathrm{Set}$, with values in a universe $w$, whose category of elements is cofiltered and initially small, and which sends covering sieves to jointly surjective families.
--
--   The **universe lift** of $\Phi$ is the point whose fibre functor is the composite of the fibre functor of $\Phi$ with the universe lift $\mathrm{Type}_w\to\mathrm{Type}_{\max(w,w')}$. The category of elements of the lifted functor is equivalent to that of the original one, which gives the cofilteredness and the smallness condition; joint surjectivity on covering sieves is inherited.
--
--   The lift does not change the point mathematically. It is needed when sheaves with values in a larger universe than that of the fibre functor are evaluated at the point, as happens for abelian étale sheaves.
--
--   The bundle also records that the lift does not change stalks: the presheaf fibre and the sheaf fibre at the lifted point are naturally isomorphic to those at the original point.
--
--   **Conservativity.** Let $S$ be a scheme in universe $u_0$ and let $s_i\colon\operatorname{Spec}\Omega_i\to S$ be morphisms from spectra of separably closed fields whose images cover $S$. Then the universe-lifted points of the small étale site of $S$ attached to the $s_i$ form a conservative family for sheaves of sets valued in $\mathrm{Type}_{u_0+1}$. This is Mathlib's `AlgebraicGeometry.Scheme.isConservative_pointSmallEtale` transported along the lift; it is proved here because later definitions of the project depend on it.
-- source:
--   Points of a site: SGA 4, Exposé IV, 6.3, as cited in Mathlib (`Mathlib/CategoryTheory/Sites/Point/Basic.lean`, definition `GrothendieckTopology.Point`). Conservativity of geometric points: Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU), p. 38; Mathlib, `AlgebraicGeometry.Scheme.isConservative_pointSmallEtale`. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Universe lift of a point of a site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale

universe w w' v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : J.Point.{w})

/-- The functor from the category of elements of the universe-lifted fibre functor to that of the fibre functor of `Φ`. -/
@[simps]
def uliftElementsFunctor : (Φ.fiber ⋙ uliftFunctor.{w'}).Elements ⥤ Φ.fiber.Elements where
  obj t := ⟨t.1, t.2.down⟩
  map {t₁ t₂} g := ⟨g.1, congrArg ULift.down g.2⟩

/-- The functor from the category of elements of the fibre functor of `Φ` to that of its universe lift. -/
@[simps]
def uliftElementsInverse : Φ.fiber.Elements ⥤ (Φ.fiber ⋙ uliftFunctor.{w'}).Elements where
  obj t := ⟨t.1, ULift.up t.2⟩
  map {t₁ t₂} g := ⟨g.1, congrArg ULift.up g.2⟩

/-- The equivalence between the categories of elements of the fibre functor of `Φ` and of its universe lift. -/
def uliftElementsEquiv : (Φ.fiber ⋙ uliftFunctor.{w'}).Elements ≌ Φ.fiber.Elements where
  functor := uliftElementsFunctor Φ
  inverse := uliftElementsInverse Φ
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    ext; change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    ext; change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp)
  functor_unitIso_comp X := by
    ext; change 𝟙 X.1 ≫ 𝟙 X.1 = 𝟙 X.1; simp

/-- The comparison functor between the categories of elements of the lifted and of the original fibre functor is an equivalence. -/
instance isEquivalence_uliftElementsFunctor : (uliftElementsFunctor.{w, w'} Φ).IsEquivalence :=
  (uliftElementsEquiv.{w, w'} Φ).isEquivalence_functor

/-- The opposite of the comparison functor between the categories of elements is final. -/
instance final_op_uliftElementsFunctor : (uliftElementsFunctor.{w, w'} Φ).op.Final :=
  Functor.final_of_isRightAdjoint _

/-- The point of the site whose fibre functor is that of `Φ` followed by the universe lift. -/
def Point.ulift : J.Point.{max w w'} where
  fiber := Φ.fiber ⋙ uliftFunctor.{w'}
  isCofiltered := IsCofiltered.of_equivalence (uliftElementsEquiv.{w, w'} Φ).symm
  initiallySmall := by
    have : (AsSmall.equiv.{w, w, max w w'} (C := InitialModel.{w} Φ.fiber.Elements)).inverse.Initial :=
      inferInstance
    have : (uliftElementsEquiv.{w, w'} Φ).inverse.Initial := inferInstance
    exact InitiallySmall.mk' (AsSmall.equiv.inverse ⋙ fromInitialModel.{w} Φ.fiber.Elements ⋙
      (uliftElementsEquiv.{w, w'} Φ).inverse)
  jointly_surjective {X} R hR x := by
    obtain ⟨Y, f, hf, y, hy⟩ := Φ.jointly_surjective R hR x.down
    exact ⟨Y, f, hf, ULift.up y, congrArg ULift.up hy⟩

section Fiber

variable {A : Type*} [Category* A] [HasColimitsOfSize.{max w w', max w w'} A]
  [HasColimitsOfSize.{w, w} A]

/-- Colimits indexed by the opposite of the category of elements of the lifted fibre functor exist. -/
instance hasColimitsOfShape_op_uliftElements : HasColimitsOfShape (Φ.fiber ⋙ uliftFunctor.{w'}).Elementsᵒᵖ A :=
  inferInstanceAs (HasColimitsOfShape (Point.ulift.{w, w'} Φ).fiber.Elementsᵒᵖ A)

/-- The presheaf fibre functor at the universe-lifted point is naturally isomorphic to the presheaf fibre functor at the original point. -/
def presheafFiberUliftIso :
    (Point.ulift.{w, w'} Φ).presheafFiber (A := A) ≅ Φ.presheafFiber (A := A) :=
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft _ _ _).obj (CategoryOfElements.π Φ.fiber).op)
    (Functor.Final.colimIso (uliftElementsFunctor.{w, w'} Φ).op)

/-- The sheaf fibre functor at the universe-lifted point is naturally isomorphic to the sheaf fibre functor at the original point. -/
def sheafFiberUliftIso :
    (Point.ulift.{w, w'} Φ).sheafFiber (A := A) ≅ Φ.sheafFiber (A := A) :=
  Functor.isoWhiskerLeft _ (presheafFiberUliftIso Φ)

end Fiber

end WeilConjectures.Etale

namespace WeilConjectures.Etale

open AlgebraicGeometry

universe u₀

set_option backward.isDefEq.respectTransparency false in

/-- For morphisms from spectra of separably closed fields whose images cover a scheme `S` in universe `u₀`, the universe-lifted points of the small étale site form a conservative family for sheaves of sets valued in `Type (u₀ + 1)`. -/
lemma isConservative_pointSmallEtale_ulift {ι : Type*} {S : Scheme.{u₀}}
    {Ω : ι → Type u₀} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ S) (hs : ⋃ i, Set.range (s i) = .univ) :
    (ObjectProperty.ofObj (fun i ↦
      Point.ulift.{u₀, u₀ + 1} (Scheme.pointSmallEtale (s i)))).IsConservativeFamilyOfPoints :=
  .mk' (fun X R hR ↦ by
    obtain ⟨α, T, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ : ∃ i, s i default = X.hom x := by
      have := Set.mem_univ (X.hom x)
      simp only [← hs, Functor.id_obj, Set.mem_iUnion, Set.mem_range] at this
      obtain ⟨i, y, hy⟩ := this
      obtain rfl := Subsingleton.elim y default
      exact ⟨i, hy⟩
    obtain ⟨x', hx'⟩ :=
      Scheme.pointSmallEtaleFiberObjToPreimage_surjective (s i) hi X ⟨x, by simp⟩
    rw [Subtype.ext_iff] at hx'
    simp only [Functor.id_obj, Scheme.pointSmallEtaleFiberObjToPreimage_coe,
      Scheme.Etale.forget_obj_left] at hx'
    subst hx'
    obtain ⟨W, g, ⟨Z, p, _, ⟨a⟩, rfl⟩, ⟨y⟩, hy⟩ := hR ⟨_, ⟨i⟩⟩ (ULift.up x')
    have hy' := congrArg ULift.down hy
    subst hy'
    exact ⟨a, (Scheme.pointSmallEtaleFiberObjToPreimage (s i) hi (y ≫ p.hom)).1, rfl⟩)

end WeilConjectures.Etale


