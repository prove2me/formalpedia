-- Prove2me | Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
-- name    : FiniteFields_Etale_ConstructibleSerreComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:56:41.75191+00:00
-- url     : https://prove2.me/theorems/21f11cc0-8b9a-5720-a5ae-7995e6facd20
-- title:
--   Finite local constancy along a stratification survives pullback to affine pieces
-- statement:
--   Let $q:Y\to X$ be a morphism of schemes and $F$ an abelian sheaf on the small étale site of $X$. This file contains private auxiliary results used to show that the pullback of a constructible torsion sheaf is constructible.
--
--   - An **affine factor cover** of $q$ (structure `AffineFactorCover`): finitely many affine opens $V_i\subseteq Y$ covering $Y$ and affine opens $U_i\subseteq X$ with $V_i\subseteq q^{-1}(U_i)$; such a cover exists when $Y$ is affine (it is quasi-compact).
--   - If $S$ is a constructible étale stratification of $X$ (finitely many immersions with pairwise disjoint constructible images covering $X$) and $F$ is finite locally constant on every stratum, then $q^*F$ is finite locally constant on every stratum of the pulled-back stratification of $Y$.
--   - The same holds on the pieces of an affine factor cover, after composing the stratum maps with the inclusion of the piece.
--
--   **Formalization Note.** All declarations of the file are `private`; the files that use them access them with `open private`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.5 (tag 095G), whose proof pulls back the partition adapted to $F$, p. 118. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite local constancy along a stratification survives pullback to affine pieces -/

open private FiniteFields.Etale.AffineFactorCover FiniteFields.Etale.AffineFactorCover.mk FiniteFields.Etale.AffineFactorCover.n FiniteFields.Etale.AffineFactorCover.partition FiniteFields.Etale.AffineFactorCover.pieceIdeal FiniteFields.Etale.AffineFactorCover.pieceMap FiniteFields.Etale.AffineFactorCover.pieceToTarget FiniteFields.Etale.AffineFactorCover.source FiniteFields.Etale.AffineFactorCover.sourceToTarget FiniteFields.Etale.AffineFactorCover.target from Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace FiniteFields.Etale
open private AffineFactorCover AffineFactorCover.mk AffineFactorCover.n AffineFactorCover.partition AffineFactorCover.pieceIdeal AffineFactorCover.pieceMap AffineFactorCover.pieceToTarget AffineFactorCover.source AffineFactorCover.sourceToTarget AffineFactorCover.target from Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre

open AlgebraicGeometry Topology

universe u

private theorem exists_affineFactorCover {X Y : Scheme.{u}} [IsAffine Y] (q : Y ⟶ X) :
    Nonempty (AffineFactorCover q) := by
  classical
  have hchart : ∀ y : Y, ∃ (V : Y.affineOpens) (U : X.affineOpens),
      y ∈ (V.1 : Set Y) ∧ V.1 ≤ q ⁻¹ᵁ U.1 := by
    intro y
    obtain ⟨_, ⟨U, hU, rfl⟩, hqyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (q y)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVle⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hqyU
        ((q ⁻¹ᵁ U).isOpen)
    exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hyV, hVle⟩
  choose V U hyV hVU using hchart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Y => (V y : Set Y))
    (fun y => (V y).1.2)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hyV y⟩)
  let I := {y // y ∈ t}
  letI : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨(AffineFactorCover.mk (Fintype.card I) (fun i => V (e.symm i).1) (fun i => U (e.symm i).1) (fun i => hVU (e.symm i).1) (?_))⟩
  apply Set.eq_univ_of_univ_subset
  intro y _
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  let iz : I := ⟨z, hz⟩
  exact Set.mem_iUnion.mpr ⟨e iz, by simpa [iz] using hyz⟩

namespace AffineFactorCover
open private mk n partition pieceIdeal pieceMap pieceToTarget source sourceToTarget target from Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre

variable {X Y : Scheme.{u}} {q : Y ⟶ X} (C : AffineFactorCover q)

private lemma sourceToTarget_fac (i : Fin (AffineFactorCover.n C)) :
    (AffineFactorCover.sourceToTarget C) i ≫ ((AffineFactorCover.target C) i).1.ι = ((AffineFactorCover.source C) i).1.ι ≫ q := by
  exact IsOpenImmersion.lift_fac _ _ _

private lemma pieceToTarget_fac (i : Fin (AffineFactorCover.n C)) :
    (AffineFactorCover.pieceToTarget C) i ≫ ((AffineFactorCover.target C) i).1.ι = (AffineFactorCover.pieceMap C) i ≫ q := by
  simp only [pieceToTarget, pieceMap, Category.assoc, C.sourceToTarget_fac]

private lemma range_pullback_comp_pieceMap [IsAffine Y] (i : Fin (AffineFactorCover.n C))
    {Z : Scheme.{u}} (g : Z ⟶ ((AffineFactorCover.target C) i).1.toScheme) :
    Set.range
        (Limits.pullback.fst ((AffineFactorCover.pieceToTarget C) i) g ≫ (AffineFactorCover.pieceMap C) i) =
      Set.range ((AffineFactorCover.pieceMap C) i) ∩
        ((AffineFactorCover.source C) i).1.ι ''
          ((AffineFactorCover.sourceToTarget C) i ⁻¹' Set.range g) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Scheme.Hom.comp_apply]
    refine ⟨⟨Limits.pullback.fst ((AffineFactorCover.pieceToTarget C) i) g w, rfl⟩, ?_⟩
    refine ⟨((AffineFactorCover.pieceIdeal C) i).subschemeι
      (Limits.pullback.fst ((AffineFactorCover.pieceToTarget C) i) g w), ?_, rfl⟩
    refine ⟨Limits.pullback.snd ((AffineFactorCover.pieceToTarget C) i) g w, ?_⟩
    change g (Limits.pullback.snd ((AffineFactorCover.pieceToTarget C) i) g w) =
      (AffineFactorCover.pieceToTarget C) i (Limits.pullback.fst ((AffineFactorCover.pieceToTarget C) i) g w)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congr($(Limits.pullback.condition
      (f := (AffineFactorCover.pieceToTarget C) i) (g := g)) w).symm
  · rintro ⟨⟨x, hxy⟩, ⟨z, hz, hzy⟩⟩
    have hkxz : ((AffineFactorCover.pieceIdeal C) i).subschemeι x = z := by
      apply ((AffineFactorCover.source C) i).1.ι.isEmbedding.injective
      simpa [pieceMap, Scheme.Hom.comp_apply] using hxy.trans hzy.symm
    obtain ⟨s, hs⟩ := hz
    obtain ⟨w, hwfst, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (AffineFactorCover.pieceToTarget C) i) (g := g) x s (by
      simpa [pieceToTarget, Scheme.Hom.comp_apply, hkxz] using hs.symm)
    refine ⟨w, ?_⟩
    simpa [Scheme.Hom.comp_apply, hwfst] using hxy

private lemma range_pullback_comp_pieceMap_constructible [IsAffine Y] (i : Fin (AffineFactorCover.n C))
    (S : ConstructibleEtaleStratification ((AffineFactorCover.target C) i).1.toScheme) (j : S.ι) :
    IsConstructible
      (Set.range
        (Limits.pullback.fst ((AffineFactorCover.pieceToTarget C) i) (S.map j) ≫ (AffineFactorCover.pieceMap C) i)) := by
  rw [C.range_pullback_comp_pieceMap]
  apply IsConstructible.inter
  · exact ((AffineFactorCover.partition C).range_constructible (ULift.up i))
  · exact (((AffineFactorCover.sourceToTarget C) i).isConstructible_preimage (S.range_constructible j)).image_of_isOpenEmbedding
      ((AffineFactorCover.source C) i).1.ι.isOpenEmbedding (by
        rw [Scheme.Opens.range_ι]
        exact ((AffineFactorCover.source C) i).2.isCompact.isRetrocompact ((AffineFactorCover.source C) i).1.2)

end AffineFactorCover

private theorem finiteLocallyConstant_pullback_stratification
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (q : Y ⟶ X) (S : ConstructibleEtaleStratification X)
    (hS : ∀ i : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F))
    (i : (S.pullback q).ι) :
    IsFiniteLocallyConstant
      ((smallEtalePullback ((S.pullback q).map i)).obj
        ((smallEtalePullback q).obj F)) := by
  change S.ι at i
  change IsFiniteLocallyConstant
    ((smallEtalePullback (Limits.pullback.fst q (S.map i))).obj
      ((smallEtalePullback q).obj F))
  let p := Limits.pullback.snd q (S.map i)
  have hp := isFiniteLocallyConstant_pullback p (hS i)
  let e :
      (smallEtalePullback (Limits.pullback.fst q (S.map i))).obj
          ((smallEtalePullback q).obj F) ≅
        (smallEtalePullback p).obj ((smallEtalePullback (S.map i)).obj F) := by
    have hc : Limits.pullback.fst q (S.map i) ≫ q = p ≫ S.map i :=
      Limits.pullback.condition
    let e₁ := ((smallEtalePullbackComp
      (Limits.pullback.fst q (S.map i)) q).app F).symm
    rw [hc] at e₁
    exact e₁ ≪≫
      (smallEtalePullbackComp p (S.map i)).app F
  exact (isFiniteLocallyConstant_iso e).mpr hp

private theorem finiteLocallyConstant_on_affineFactorPiece
    {X Y : Scheme.{u}} [IsAffine Y] (q : Y ⟶ X) {F : SmallEtaleAbelianSheaf X}
    (C : AffineFactorCover q) (i : Fin (AffineFactorCover.n C))
    (S : ConstructibleEtaleStratification ((AffineFactorCover.target C) i).1.toScheme)
    (hS : ∀ j : S.ι,
      IsFiniteLocallyConstant
        ((smallEtalePullback (S.map j)).obj
          ((smallEtalePullback ((AffineFactorCover.target C) i).1.ι).obj F)))
    (j : S.ι) :
    IsFiniteLocallyConstant
      ((smallEtalePullback
        ((S.pullback ((AffineFactorCover.pieceToTarget C) i)).map j ≫ (AffineFactorCover.pieceMap C) i)).obj
        ((smallEtalePullback q).obj F)) := by
  have hj := finiteLocallyConstant_pullback_stratification
    ((AffineFactorCover.pieceToTarget C) i) S hS j
  let t := (S.pullback ((AffineFactorCover.pieceToTarget C) i)).map j
  let ebase :
      (smallEtalePullback ((AffineFactorCover.pieceMap C) i)).obj
          ((smallEtalePullback q).obj F) ≅
        (smallEtalePullback ((AffineFactorCover.pieceToTarget C) i)).obj
          ((smallEtalePullback ((AffineFactorCover.target C) i).1.ι).obj F) := by
    let e := ((smallEtalePullbackComp ((AffineFactorCover.pieceMap C) i) q).app F).symm
    rw [← C.pieceToTarget_fac i] at e
    exact e ≪≫
      (smallEtalePullbackComp ((AffineFactorCover.pieceToTarget C) i) ((AffineFactorCover.target C) i).1.ι).app F
  let e :
      (smallEtalePullback (t ≫ (AffineFactorCover.pieceMap C) i)).obj
          ((smallEtalePullback q).obj F) ≅
        (smallEtalePullback t).obj
          ((smallEtalePullback ((AffineFactorCover.pieceToTarget C) i)).obj
            ((smallEtalePullback ((AffineFactorCover.target C) i).1.ι).obj F)) :=
    (smallEtalePullbackComp t ((AffineFactorCover.pieceMap C) i)).app
        ((smallEtalePullback q).obj F) ≪≫
      (smallEtalePullback t).mapIso ebase
  exact (isFiniteLocallyConstant_iso e).mpr hj

end FiniteFields.Etale


