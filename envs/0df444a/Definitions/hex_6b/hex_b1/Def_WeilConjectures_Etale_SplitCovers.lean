-- Prove2me | Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
-- name    : WeilConjectures_Etale_SplitCovers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:38.196591+00:00
-- url     : https://prove2.me/theorems/6bb188a3-208a-5517-a5c1-023fd059314c
-- title:
--   Split étale covers and finite locally constant sheaves
-- statement:
--   A `SplitCover π` of $\pi:Y\to X$ is a finite family of sections of $\pi$ that are open immersions with disjoint images covering $Y$ ($Y\simeq\coprod_kX$ over $X$). Finite biproducts of finite locally constant sheaves are finite locally constant (`isFiniteLocallyConstant_biproduct`); auxiliary criteria for maps into and out of biproducts to be isomorphisms.
-- source:
--   Formulation of this project (SGA 4, Exp. IX, §2). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_ea.hex_90.Def_FiniteFields_Etale_ConstructibleStalks
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_f8.hex_8f.Def_FiniteFields_Etale_Points
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_52.hex_70.Def_WeilConjectures_Etale_ShriekStrataFiniteLocallyConstant
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Split étale covers and finite locally constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

instance hasFiniteBiproducts_smallEtale (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

section Biproduct

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasFiniteBiproducts C] (G : C ⥤ D) [G.Additive] {n : ℕ} (f : Fin n → C)

lemma isIso_map_biproduct_desc {H : C} (d : ∀ k, f k ⟶ H) (l : Fin n)
    (hz : ∀ k, k ≠ l → IsZero (G.obj (f k))) (hl : IsIso (G.map (d l))) :
    IsIso (G.map (biproduct.desc d)) := by
  have hπ : ∀ k, k ≠ l → G.map (biproduct.π f k) = 0 := fun k hk ↦ (hz k hk).eq_of_tgt _ _
  have hdesc : G.map (biproduct.desc d) = G.map (biproduct.π f l) ≫ G.map (d l) := by
    rw [biproduct.desc_eq, G.map_sum, Finset.sum_eq_single l (fun k _ hk ↦ by
      rw [G.map_comp, hπ k hk, zero_comp]) (by simp), G.map_comp]
  have htot : G.map (biproduct.π f l) ≫ G.map (biproduct.ι f l) = 𝟙 _ := by
    have h := congrArg G.map (biproduct.total (f := f))
    rw [G.map_sum, G.map_id, Finset.sum_eq_single l (fun k _ hk ↦ by
      rw [G.map_comp, hπ k hk, zero_comp]) (by simp), G.map_comp] at h
    exact h
  refine ⟨inv (G.map (d l)) ≫ G.map (biproduct.ι f l), ?_, ?_⟩
  · rw [hdesc, Category.assoc, IsIso.hom_inv_id_assoc, htot]
  · rw [Category.assoc, ← G.map_comp, biproduct.ι_desc, IsIso.inv_hom_id]

lemma isIso_map_biproduct_lift {H : C} (d : ∀ k, H ⟶ f k) (l : Fin n)
    (hz : ∀ k, k ≠ l → IsZero (G.obj (f k))) (hl : IsIso (G.map (d l))) :
    IsIso (G.map (biproduct.lift d)) := by
  have hι : ∀ k, k ≠ l → G.map (biproduct.ι f k) = 0 := fun k hk ↦ (hz k hk).eq_of_src _ _
  have hlift : G.map (biproduct.lift d) = G.map (d l) ≫ G.map (biproduct.ι f l) := by
    rw [biproduct.lift_eq, G.map_sum, Finset.sum_eq_single l (fun k _ hk ↦ by
      rw [G.map_comp, hι k hk, comp_zero]) (by simp), G.map_comp]
  have htot : G.map (biproduct.π f l) ≫ G.map (biproduct.ι f l) = 𝟙 _ := by
    have h := congrArg G.map (biproduct.total (f := f))
    rw [G.map_sum, G.map_id, Finset.sum_eq_single l (fun k _ hk ↦ by
      rw [G.map_comp, hι k hk, comp_zero]) (by simp), G.map_comp] at h
    exact h
  refine ⟨G.map (biproduct.π f l) ≫ inv (G.map (d l)), ?_, ?_⟩
  · rw [← Category.assoc, ← G.map_comp, biproduct.lift_π, IsIso.hom_inv_id]
  · rw [hlift, Category.assoc, IsIso.inv_hom_id_assoc, htot]

end Biproduct

section FLC

variable {X : Scheme.{u}}

theorem isFiniteLocallyConstant_biprod {F G : SmallEtaleAbelianSheaf X}
    (hF : IsFiniteLocallyConstant F) (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant (F ⊞ G) := by
  let K : ShortComplex (SmallEtaleAbelianSheaf X) :=
    ShortComplex.mk (biprod.inl : F ⟶ F ⊞ G) (biprod.snd : F ⊞ G ⟶ G) (by simp)
  have hK : K.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact
  exact isFiniteLocallyConstant_extension K hK hF hG

abbrev flcProp (X : Scheme.{u}) : ObjectProperty (SmallEtaleAbelianSheaf X) :=
  fun F ↦ IsFiniteLocallyConstant F

instance flcProp_isClosedUnderIsomorphisms (X : Scheme.{u}) : (flcProp X).IsClosedUnderIsomorphisms where
  of_iso e h := (isFiniteLocallyConstant_iso e).mp h

instance flcProp_containsZero (X : Scheme.{u}) : (flcProp X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isFiniteLocallyConstant_zero X⟩

instance flcProp_isClosedUnderBinaryProducts (X : Scheme.{u}) : (flcProp X).IsClosedUnderBinaryProducts := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  let e : limit F ≅ F.obj ⟨WalkingPair.left⟩ ⊞ F.obj ⟨WalkingPair.right⟩ :=
    HasLimit.isoOfNatIso (diagramIsoPair F) ≪≫ (biprod.isoProd _ _).symm
  exact (isFiniteLocallyConstant_iso e).mpr
    (isFiniteLocallyConstant_biprod (hF _) (hF _))

instance flcProp_isClosedUnderFiniteProducts (X : Scheme.{u}) : (flcProp X).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

theorem isFiniteLocallyConstant_biproduct {n : ℕ} (f : Fin n → SmallEtaleAbelianSheaf X)
    (hf : ∀ k, IsFiniteLocallyConstant (f k)) : IsFiniteLocallyConstant (⨁ f) :=
  (isFiniteLocallyConstant_iso (biproduct.isoProduct f)).mpr
    ((flcProp X).prop_product hf)

end FLC

structure SplitCover {X Y : Scheme.{u}} (π : Y ⟶ X) where

  n : ℕ

  σ : Fin n → (X ⟶ Y)
  σ_π : ∀ k, σ k ≫ π = 𝟙 X
  isOpenImmersion : ∀ k, IsOpenImmersion (σ k)
  cover : ∀ y : Y, ∃ k, y ∈ Set.range (σ k)
  disjoint : ∀ k l, k ≠ l → Disjoint (Set.range (σ k)) (Set.range (σ l))

namespace SplitCover

variable {X Y : Scheme.{u}} {π : Y ⟶ X} (S : SplitCover π)

instance isOpenImmersion_σ (k : Fin S.n) : IsOpenImmersion (S.σ k) := S.isOpenImmersion k

instance etale_σ (k : Fin S.n) : Etale (S.σ k) := inferInstance

lemma isEmpty_pullback (k l : Fin S.n) (hkl : k ≠ l) : IsEmpty ↑(pullback (S.σ k) (S.σ l)) := by
  refine ⟨fun p ↦ ?_⟩
  refine Set.disjoint_left.1 (S.disjoint k l hkl) ⟨pullback.fst (S.σ k) (S.σ l) p, rfl⟩
    ⟨pullback.snd (S.σ k) (S.σ l) p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]

def sheafFiberIso (k : Fin S.n) (x : X) :
    (Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (geomPt X x ≫ S.σ k))).sheafFiber
      (A := Ab.{u + 1}) ≅ restr (S.σ k) ⋙ sf (Scheme.pointSmallEtale (geomPt X x)) :=
  sheafFiberUliftIso _ ≪≫ sheafFiberPullbackIso (S.σ k) (geomPt X x) ≪≫
    Functor.isoWhiskerRight (restrIsoPullback (S.σ k)).symm _

instance additive_restr_σ (k : Fin S.n) : (restr (S.σ k)).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

end SplitCover

section Split

variable {X Y : Scheme.{u}}

def restrIdIso (X : Scheme.{u}) : restr (𝟙 X) ≅ 𝟭 (SmallEtaleAbelianSheaf X) :=
  restrIsoPullback (𝟙 X) ≪≫ smallEtalePullbackId X

def shriekIdIso (X : Scheme.{u}) : shriek (𝟙 X) ≅ 𝟭 (SmallEtaleAbelianSheaf X) :=
  (shriekAdj (𝟙 X)).leftAdjointUniq (Adjunction.id.ofNatIsoRight (restrIdIso X).symm)

lemma isFiniteLocallyConstant_pushforward_of_eq_id (e : X ⟶ X) (he : e = 𝟙 X)
    {K : SmallEtaleAbelianSheaf X} (hK : IsFiniteLocallyConstant K) :
    IsFiniteLocallyConstant ((smallEtalePushforward e).obj K) := by
  subst he
  exact (isFiniteLocallyConstant_iso ((smallEtalePushforwardId X).app K)).mpr hK

lemma isFiniteLocallyConstant_shriek_of_eq_id (e : X ⟶ X) [Etale e] (he : e = 𝟙 X)
    {K : SmallEtaleAbelianSheaf X} (hK : IsFiniteLocallyConstant K) :
    IsFiniteLocallyConstant ((shriek e).obj K) := by
  subst he
  exact (isFiniteLocallyConstant_iso ((shriekIdIso X).app K)).mpr hK

lemma isFiniteLocallyConstant_restr {U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    {F : SmallEtaleAbelianSheaf X} (hF : IsFiniteLocallyConstant F) :
    IsFiniteLocallyConstant ((restr j).obj F) :=
  (isFiniteLocallyConstant_iso ((restrIsoPullback j).app F)).mpr
    (isFiniteLocallyConstant_pullback j hF)

variable {π : Y ⟶ X}

def shriekIsoOfEqId (e : X ⟶ X) [Etale e] (h : e = 𝟙 X) :
    shriek e ≅ 𝟭 (SmallEtaleAbelianSheaf X) := by
  subst h; exact shriekIdIso X

def pushforwardIsoOfEqId (e : X ⟶ X) (h : e = 𝟙 X) :
    smallEtalePushforward e ≅ 𝟭 (SmallEtaleAbelianSheaf X) := by
  subst h; exact smallEtalePushforwardId X

end Split

end WeilConjectures.Etale


