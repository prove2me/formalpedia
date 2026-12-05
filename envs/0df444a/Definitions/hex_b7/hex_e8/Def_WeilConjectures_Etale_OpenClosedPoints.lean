-- Prove2me | Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
-- name    : WeilConjectures_Etale_OpenClosedPoints
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:44:55.799805+00:00
-- url     : https://prove2.me/theorems/b7e8aac2-9563-400e-8ead-e4cbb4a5ca8b
-- title:
--   Geometric points of an open–closed decomposition and exactness of extension by zero
-- statement:
--   Let $j\colon U\to X$ be an open immersion and $i\colon Z\to X$ a morphism of schemes whose images cover $X$.
--
--   - For a point $t$ of a scheme $T$, the **canonical geometric point** at $t$ is the morphism $\operatorname{Spec}\kappa(t)^{\mathrm{sep}}\to T$.
--   - The geometric points $\bar u\circ j$ ($u\in U$) and $\bar z\circ i$ ($z\in Z$), lifted one universe up, form a conservative family of points of the small étale site of $X$.
--   - The stalk at $\bar u\circ j$ is the stalk of $j^*$ at $\bar u$; the stalk at $\bar z\circ i$ is the stalk of $i^*$ at $\bar z$.
--   - If moreover $U\times_XZ$ is empty, then $j_!$ preserves monomorphisms; being a left adjoint, it is exact (it preserves homology and finite limits).
--
--   The universe-size instance needed for filtered colimits of abelian groups is included.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU), p. 38, Lemma 36.2 (tag 03Q1), p. 48, and Proposition 70.3 (tag 03S5), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of an open–closed decomposition and exactness of extension by zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- Filtered colimits of size `u` are exact in the category of abelian groups of universe `u + 1`. -/
instance ab5_u : AB5OfSize.{u, u} Ab.{u + 1} := AB5OfSize_shrink.{u, u, u + 1, u + 1} Ab.{u + 1}

/-- The canonical geometric point at a point `t` of a scheme: the spectrum of a separable closure of the residue field at `t`. -/
def geomPt (T : Scheme.{u}) (t : T) : Spec (.of (SeparableClosure (T.residueField t))) ⟶ T :=
  (Scheme.SpecToEquivOfField (SeparableClosure (T.residueField t)) _).2
    ⟨t, CommRingCat.ofHom (algebraMap (T.residueField t) _)⟩

lemma geomPt_default (T : Scheme.{u}) (t : T) : geomPt T t default = t := by
  simp [geomPt, Scheme.SpecToEquivOfField]

variable {U Z X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)

/-- The separably closed fields indexing the geometric points of `X` coming from `U` and from `Z`. -/
abbrev ocField : U ⊕ Z → Type u :=
  Sum.elim (fun t ↦ SeparableClosure (U.residueField t)) (fun t ↦ SeparableClosure (Z.residueField t))

instance ocField.instField (t : U ⊕ Z) : Field (ocField t) := by cases t <;> exact inferInstanceAs (Field (SeparableClosure _))

instance ocField.instIsSepClosed (t : U ⊕ Z) : IsSepClosed (ocField t) := by
  cases t <;> exact inferInstanceAs (IsSepClosed (SeparableClosure _))

/-- The geometric points of `X` obtained from the canonical geometric points of `U` and of `Z` by composing with `j` and with `i`. -/
def ocPt : ∀ t : U ⊕ Z, Spec (.of (ocField t)) ⟶ X
  | .inl t => geomPt U t ≫ j
  | .inr t => geomPt Z t ≫ i

/-- The family of universe-lifted points of the small étale site of `X` attached to the geometric points coming from `U` and from `Z`. -/
abbrev ocPoints : ObjectProperty (smallEtaleSiteTopology X).Point.{u + 1} :=
  ObjectProperty.ofObj (fun t : U ⊕ Z ↦ Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (ocPt j i t)))

omit [IsOpenImmersion j] in

lemma isConservative_openClosed (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i) :
    (ocPoints j i).IsConservativeFamilyOfPoints := by
  apply isConservative_pointSmallEtale_ulift
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  rcases hcov x with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨.inl t, default, by change j ((geomPt U t) default) = j t; rw [geomPt_default]⟩
  · exact ⟨.inr t, default, by change i ((geomPt Z t) default) = i t; rw [geomPt_default]⟩

/-- The sheaf fibre functor at a point of the small étale site, with values in abelian groups of universe `u + 1`. -/
abbrev sf {T : Scheme.{u}} (Φ : (smallEtaleSiteTopology T).Point.{u}) :
    SmallEtaleAbelianSheaf T ⥤ Ab.{u + 1} :=
  Φ.sheafFiber (A := Ab.{u + 1})

/-- The stalk at the image in `X` of a geometric point of `U` is the stalk at that point of the restriction to `U`. -/
def sheafFiberOpenIso [Etale j] (t : U) :
    (Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (ocPt j i (.inl t)))).sheafFiber
      (A := Ab.{u + 1}) ≅ restr j ⋙ sf (Scheme.pointSmallEtale (geomPt U t)) :=
  sheafFiberUliftIso _ ≪≫ sheafFiberPullbackIso j (geomPt U t) ≪≫
    Functor.isoWhiskerRight (restrIsoPullback j).symm _

/-- The stalk at the image in `X` of a geometric point of `Z` is the stalk at that point of the inverse image on `Z`. -/
def sheafFiberClosedIso (t : Z) :
    (Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (ocPt j i (.inr t)))).sheafFiber
      (A := Ab.{u + 1}) ≅ smallEtalePullback i ⋙ sf (Scheme.pointSmallEtale (geomPt Z t)) :=
  sheafFiberUliftIso _ ≪≫ sheafFiberPullbackIso i (geomPt Z t)

lemma mono_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} (f : A ⟶ B) : Mono (F.map f) ↔ Mono (G.map f) := by
  constructor <;> intro h
  · rw [← NatIso.naturality_1 e f]; infer_instance
  · rw [← NatIso.naturality_2 e f]; infer_instance

lemma shriek_preservesMonomorphisms [IsEmpty ↑(pullback j i)]
    (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i) :
    (shriek j).PreservesMonomorphisms := by
  constructor
  intro F G φ hφ
  have key : ∀ Φ : (ocPoints j i).FullSubcategory,
      Mono (Φ.obj.sheafFiber (A := Ab.{u + 1}).map ((shriek j).map φ)) := by
    rintro ⟨_, ⟨t⟩⟩
    cases t with
    | inl t =>
      change Mono ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (ocPt j i (.inl t)))).sheafFiber.map
        ((shriek j).map φ))
      rw [mono_map_iff_of_iso (sheafFiberOpenIso j i t)]
      change Mono ((sf _).map ((restr j).map ((shriek j).map φ)))
      have h := (shriekAdj j).unit.naturality φ
      have e : (restr j).map ((shriek j).map φ) =
          inv ((shriekAdj j).unit.app F) ≫ φ ≫ (shriekAdj j).unit.app G := by
        rw [IsIso.eq_inv_comp]; exact h.symm
      rw [e, Functor.map_comp, Functor.map_comp]
      have : PreservesFiniteLimits (sf (Scheme.pointSmallEtale (geomPt U t))) := inferInstance
      have : (sf (Scheme.pointSmallEtale (geomPt U t))).PreservesMonomorphisms := inferInstance
      have : Mono ((sf (Scheme.pointSmallEtale (geomPt U t))).map φ) := inferInstance
      infer_instance
    | inr t =>
      change Mono ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (ocPt j i (.inr t)))).sheafFiber.map
        ((shriek j).map φ))
      rw [mono_map_iff_of_iso (sheafFiberClosedIso j i t)]
      have hz : IsZero ((sf (Scheme.pointSmallEtale (geomPt Z t))).obj
          ((smallEtalePullback i).obj ((shriek j).obj F))) :=
        Functor.map_isZero _ (isZero_pullback_shriek j i F)
      exact hz.mono _
  exact ((isConservative_openClosed j i hcov).jointlyReflectMonomorphisms Ab.{u + 1}).mono _

/-- Extension by zero along an étale morphism is an additive functor. -/
instance shriek_additive [Etale j] : (shriek j).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

lemma shriek_preservesHomology [IsEmpty ↑(pullback j i)]
    (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i) :
    (shriek j).PreservesHomology := by
  have := shriek_preservesMonomorphisms j i hcov
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

lemma shriek_preservesFiniteLimits [IsEmpty ↑(pullback j i)]
    (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i) :
    PreservesFiniteLimits (shriek j) := by
  have := shriek_preservesHomology j i hcov
  exact Functor.preservesFiniteLimits_of_preservesHomology _

end WeilConjectures.Etale


