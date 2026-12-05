-- Prove2me | Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
-- name    : FiniteFields_Etale_FiniteLocalSystems
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:40:45.24228+00:00
-- url     : https://prove2.me/theorems/0ee50e00-9d6d-45bf-8bcb-2dcd369abdcc
-- title:
--   Finite locally constant abelian étale sheaves
-- statement:
--   Let $X$ be a scheme. An abelian étale sheaf $F$ on $X$ is **finite locally constant** if there is a jointly surjective étale family $\{U_k\to X\}$ and finite abelian groups $A_k$ with $F|_{U_k}\cong\underline{A_k}$.
--
--   The bundle proves the following stability properties.
--
--   - The property is invariant under isomorphism; the zero sheaf has it.
--   - It is preserved by inverse image along any morphism of schemes $Y\to X$.
--   - The kernel and the cokernel of a morphism between finite locally constant sheaves are finite locally constant.
--   - In a short exact sequence, if the outer terms are finite locally constant then so is the middle term.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 64.1 (tag 03RU), p. 100, Lemma 64.2 (tag 095A), p. 100, and Lemma 64.6 (tag 03RX), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite locally constant abelian étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace FiniteFields.Etale

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u

private abbrev ConstSheaf (X : Scheme.{u}) :=
  constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}

private abbrev ZeroCoefficient : Ab.{u + 1} :=
  AddCommGrpCat.of PUnit.{u + 2}

/-- An abelian étale sheaf is finite locally constant if it becomes isomorphic to constant sheaves with finite values on the members of a jointly surjective étale covering. -/
def IsFiniteLocallyConstant {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X) : Prop :=
  Nonempty (FiniteLocallyConstantPresentation F)

private def FiniteLocallyConstantPresentation.mapIso
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (e : F ≅ G) :
    FiniteLocallyConstantPresentation G where
  cover := P.cover
  over := P.over
  etale := P.etale
  coefficient := P.coefficient
  coefficient_finite := P.coefficient_finite
  pullbackIso j := (smallEtalePullback (P.cover.f j)).mapIso e.symm ≪≫ P.pullbackIso j

theorem isFiniteLocallyConstant_iso {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) :
    IsFiniteLocallyConstant F ↔ IsFiniteLocallyConstant G := by
  constructor
  · rintro ⟨P⟩
    exact ⟨P.mapIso e⟩
  · rintro ⟨Q⟩
    exact ⟨Q.mapIso e.symm⟩

private def zeroFiniteLocallyConstantPresentation (X : Scheme.{u}) :
    FiniteLocallyConstantPresentation (0 : SmallEtaleAbelianSheaf X) := by
  let cover := Scheme.coverOfIsIso (P := @AlgebraicGeometry.Etale) (𝟙 X)
  letI : X.Over X := ⟨𝟙 X⟩
  let over : cover.Over X := by
    letI (j : cover.I₀) : (cover.X j).Over X := ⟨cover.f j⟩
    exact { isOver_map := fun _ => { comp_over := rfl } }
  exact {
    cover := cover
    over := over
    etale := by
      letI := over
      exact fun j => cover.map_prop j
    coefficient := fun _ => ZeroCoefficient
    coefficient_finite := fun _ => inferInstance
    pullbackIso := fun j =>
      (smallEtalePullback (cover.f j)).mapZeroObject ≪≫
        ((ConstSheaf (cover.X j)).mapZeroObject).symm ≪≫
        (ConstSheaf (cover.X j)).mapIso
          (AddCommGrpCat.isZero_of_subsingleton ZeroCoefficient).isoZero.symm }

theorem isFiniteLocallyConstant_zero (X : Scheme.{u}) :
    IsFiniteLocallyConstant (0 : SmallEtaleAbelianSheaf X) :=
  ⟨zeroFiniteLocallyConstantPresentation X⟩

private def FiniteLocallyConstantPresentation.pullbackCover
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) Y := by
  letI : X.Over X := ⟨𝟙 X⟩
  letI : Y.Over X := ⟨f⟩
  letI : P.cover.Over X := P.over
  letI : f.IsOver X := ⟨Category.comp_id f⟩
  exact P.cover.pullbackCoverOver X f

private def FiniteLocallyConstantPresentation.pullbackCoverToOriginal
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X)
    (j : (P.pullbackCover f).I₀) :
    (P.pullbackCover f).X j ⟶ P.cover.X j := by
  letI : X.Over X := ⟨𝟙 X⟩
  letI : Y.Over X := ⟨f⟩
  letI : P.cover.Over X := P.over
  letI : f.IsOver X := ⟨Category.comp_id f⟩
  exact (pullback.snd (f.asOver X) ((P.cover.f j).asOver X)).left

private lemma FiniteLocallyConstantPresentation.pullbackCover_condition
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X)
    (j : (P.pullbackCover f).I₀) :
    (P.pullbackCover f).f j ≫ f = P.pullbackCoverToOriginal f j ≫ P.cover.f j := by
  letI : X.Over X := ⟨𝟙 X⟩
  letI : Y.Over X := ⟨f⟩
  letI : P.cover.Over X := P.over
  letI : f.IsOver X := ⟨Category.comp_id f⟩
  exact congrArg CategoryTheory.Over.Hom.left
    (pullback.condition (f := f.asOver X) (g := (P.cover.f j).asOver X))

private def FiniteLocallyConstantPresentation.pullbackPresentation
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X) :
    FiniteLocallyConstantPresentation ((smallEtalePullback f).obj F) := by
  let cover := P.pullbackCover f
  letI : X.Over X := ⟨𝟙 X⟩
  letI : Y.Over X := ⟨f⟩
  letI : P.cover.Over X := P.over
  let over : cover.Over Y := by
    letI (j : cover.I₀) : (cover.X j).Over Y := ⟨cover.f j⟩
    exact { isOver_map := fun _ => { comp_over := rfl } }
  exact {
    cover := cover
    over := over
    etale := by
      letI := over
      exact fun j => cover.map_prop j
    coefficient := fun j => P.coefficient j
    coefficient_finite := fun j => P.coefficient_finite j
    pullbackIso := fun j => by
      let e := ((smallEtalePullbackComp (cover.f j) f).app F).symm
      rw [P.pullbackCover_condition f j] at e
      exact
        e ≪≫
          (smallEtalePullbackComp (P.pullbackCoverToOriginal f j)
            (P.cover.f j)).app F ≪≫
          (smallEtalePullback (P.pullbackCoverToOriginal f j)).mapIso (P.pullbackIso j) ≪≫
          (smallEtalePullbackConstantIso
            (P.pullbackCoverToOriginal f j)).app (P.coefficient j) }

theorem isFiniteLocallyConstant_pullback {X Y : Scheme.{u}}
    (f : Y ⟶ X) {F : SmallEtaleAbelianSheaf X}
    (hF : IsFiniteLocallyConstant F) :
    IsFiniteLocallyConstant ((smallEtalePullback f).obj F) := by
  obtain ⟨P⟩ := hF
  exact ⟨P.pullbackPresentation f⟩

private noncomputable def finiteLocallyConstantMorphismCover
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) X := by
  let C := P.commonCover Q
  exact C.bind fun i => by
    letI := P.coefficient_finite i.1
    letI := Q.coefficient_finite i.2
    exact finiteConstantMorphismRefinement
      ((smallEtalePullback (C.f i)).map φ)
      (P.coefficient i.1) (Q.coefficient i.2)
      (P.commonCoverLeftIso Q i) (P.commonCoverRightIso Q i)

@[reducible] private def finiteLocallyConstantMorphismCover_over
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) :
    (finiteLocallyConstantMorphismCover φ P Q).Over X := by
  let cover := finiteLocallyConstantMorphismCover φ P Q
  letI (j : cover.I₀) : (cover.X j).Over X := ⟨cover.f j⟩
  exact { isOver_map := fun _ => { comp_over := rfl } }

private noncomputable def finiteLocallyConstantMorphismCoefficient
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    P.coefficient j.1.1 ⟶ Q.coefficient j.1.2 := by
  letI := P.coefficient_finite j.1.1
  letI := Q.coefficient_finite j.1.2
  exact finiteConstantMorphismRefinement_hom
    ((smallEtalePullback ((P.commonCover Q).f j.1)).map φ)
    (P.coefficient j.1.1) (Q.coefficient j.1.2)
    (P.commonCoverLeftIso Q j.1) (P.commonCoverRightIso Q j.1) j.2

private def finiteLocallyConstantMorphismCoverToCommon
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    (finiteLocallyConstantMorphismCover φ P Q).X j ⟶
      (P.commonCover Q).X j.1 := by
  letI := P.coefficient_finite j.1.1
  letI := Q.coefficient_finite j.1.2
  exact (finiteConstantMorphismRefinement
    ((smallEtalePullback ((P.commonCover Q).f j.1)).map φ)
    (P.coefficient j.1.1) (Q.coefficient j.1.2)
    (P.commonCoverLeftIso Q j.1) (P.commonCoverRightIso Q j.1)).f j.2

private def finiteLocallyConstantMorphismLeftIso
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).obj
        ((smallEtalePullback ((P.commonCover Q).f j.1)).obj F) ≅
      (ConstSheaf ((finiteLocallyConstantMorphismCover φ P Q).X j)).obj
        (P.coefficient j.1.1) := by
  letI := P.coefficient_finite j.1.1
  letI := Q.coefficient_finite j.1.2
  exact
    (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).mapIso
        (P.commonCoverLeftIso Q j.1) ≪≫
      (smallEtalePullbackConstantIso
        (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).app
          (P.coefficient j.1.1)

private def finiteLocallyConstantMorphismRightIso
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).obj
        ((smallEtalePullback ((P.commonCover Q).f j.1)).obj G) ≅
      (ConstSheaf ((finiteLocallyConstantMorphismCover φ P Q).X j)).obj
        (Q.coefficient j.1.2) := by
  letI := P.coefficient_finite j.1.1
  letI := Q.coefficient_finite j.1.2
  exact
    (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).mapIso
        (P.commonCoverRightIso Q j.1) ≪≫
      (smallEtalePullbackConstantIso
        (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).app
          (Q.coefficient j.1.2)

private lemma finiteLocallyConstantMorphismRightIso_hom
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    (finiteLocallyConstantMorphismRightIso φ P Q j).hom =
      (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).map
          (P.commonCoverRightIso Q j.1).hom ≫
        (smallEtalePullbackConstantIso
          (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).hom.app (Q.coefficient j.1.2) :=
  rfl

private lemma finiteLocallyConstantMorphismLeftIso_hom
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    (finiteLocallyConstantMorphismLeftIso φ P Q j).hom =
      (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).map
          (P.commonCoverLeftIso Q j.1).hom ≫
        (smallEtalePullbackConstantIso
          (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).hom.app (P.coefficient j.1.1) :=
  rfl

private lemma finiteLocallyConstantMorphism_commutes
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).map
          ((smallEtalePullback ((P.commonCover Q).f j.1)).map φ) ≫
        (finiteLocallyConstantMorphismRightIso φ P Q j).hom =
      (finiteLocallyConstantMorphismLeftIso φ P Q j).hom ≫
    (ConstSheaf ((finiteLocallyConstantMorphismCover φ P Q).X j)).map
          (finiteLocallyConstantMorphismCoefficient φ P Q j) := by
  letI := P.coefficient_finite j.1.1
  letI := Q.coefficient_finite j.1.2
  have h := finiteConstantMorphismRefinement_commutes
    ((smallEtalePullback ((P.commonCover Q).f j.1)).map φ)
    (P.coefficient j.1.1) (Q.coefficient j.1.2)
    (P.commonCoverLeftIso Q j.1) (P.commonCoverRightIso Q j.1) j.2
  change (smallEtalePullback (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).map
        ((P.commonCoverLeftIso Q j.1).inv ≫
          (smallEtalePullback ((P.commonCover Q).f j.1)).map φ ≫
            (P.commonCoverRightIso Q j.1).hom) ≫
      (smallEtalePullbackConstantIso
        (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).hom.app (Q.coefficient j.1.2) =
    (smallEtalePullbackConstantIso
        (finiteLocallyConstantMorphismCoverToCommon φ P Q j)).hom.app (P.coefficient j.1.1) ≫
      (ConstSheaf ((finiteLocallyConstantMorphismCover φ P Q).X j)).map
        (finiteLocallyConstantMorphismCoefficient φ P Q j) at h
  rw [finiteLocallyConstantMorphismRightIso_hom, finiteLocallyConstantMorphismLeftIso_hom,
    Category.assoc, ← h]
  simp [Functor.map_comp, Category.assoc]

private instance finiteLocallyConstantKernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (kernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := P.coefficient_finite j.1.1
  apply Finite.of_injective
    (kernel.ι (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.mono_iff_injective]
  infer_instance

private instance finiteLocallyConstantCokernelCoefficient_finite
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G)
    (j : (finiteLocallyConstantMorphismCover φ P Q).I₀) :
    Finite (ToType (cokernel (finiteLocallyConstantMorphismCoefficient φ P Q j))) := by
  letI := Q.coefficient_finite j.1.2
  apply Finite.of_surjective
    (cokernel.π (finiteLocallyConstantMorphismCoefficient φ P Q j))
  rw [← AddCommGrpCat.epi_iff_surjective]
  infer_instance

private def finiteLocallyConstantKernelPresentation
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) :
    FiniteLocallyConstantPresentation (kernel φ) := by
  let cover := finiteLocallyConstantMorphismCover φ P Q
  let over := finiteLocallyConstantMorphismCover_over φ P Q
  exact {
    cover := cover
    over := over
    etale := by
      letI := over
      exact fun j => cover.map_prop j
    coefficient := fun j => kernel (finiteLocallyConstantMorphismCoefficient φ P Q j)
    coefficient_finite := fun j => inferInstance
    pullbackIso := fun j => by
      let p := finiteLocallyConstantMorphismCoverToCommon φ P Q j
      let g := (smallEtalePullback ((P.commonCover Q).f j.1)).map φ
      let a := finiteLocallyConstantMorphismCoefficient φ P Q j
      letI : PreservesFiniteLimits (ConstSheaf (cover.X j)) := by
        dsimp only [ConstSheaf, constantSheaf]
        exact comp_preservesFiniteLimits _ _
      exact
        (smallEtalePullbackComp p ((P.commonCover Q).f j.1)).app (kernel φ) ≪≫
          (smallEtalePullback p).mapIso
            (smallEtalePullback_mapKernelIso ((P.commonCover Q).f j.1) φ) ≪≫
          smallEtalePullback_mapKernelIso p g ≪≫
          kernel.mapIso _ ((ConstSheaf (cover.X j)).map a)
            (finiteLocallyConstantMorphismLeftIso φ P Q j)
            (finiteLocallyConstantMorphismRightIso φ P Q j)
            (finiteLocallyConstantMorphism_commutes φ P Q j) ≪≫
          (PreservesKernel.iso (ConstSheaf (cover.X j)) a).symm }

theorem isFiniteLocallyConstant_kernel {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsFiniteLocallyConstant F) (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant (kernel φ) := by
  obtain ⟨P⟩ := hF
  obtain ⟨Q⟩ := hG
  exact ⟨finiteLocallyConstantKernelPresentation φ P Q⟩

private def finiteLocallyConstantCokernelPresentation
    {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (P : FiniteLocallyConstantPresentation F)
    (Q : FiniteLocallyConstantPresentation G) :
    FiniteLocallyConstantPresentation (cokernel φ) := by
  let cover := finiteLocallyConstantMorphismCover φ P Q
  let over := finiteLocallyConstantMorphismCover_over φ P Q
  exact {
    cover := cover
    over := over
    etale := by
      letI := over
      exact fun j => cover.map_prop j
    coefficient := fun j => cokernel (finiteLocallyConstantMorphismCoefficient φ P Q j)
    coefficient_finite := fun j => inferInstance
    pullbackIso := fun j => by
      let p := finiteLocallyConstantMorphismCoverToCommon φ P Q j
      let g := (smallEtalePullback ((P.commonCover Q).f j.1)).map φ
      let a := finiteLocallyConstantMorphismCoefficient φ P Q j
      letI : PreservesFiniteColimits (ConstSheaf (cover.X j)) := by
        dsimp only [ConstSheaf, constantSheaf]
        exact comp_preservesFiniteColimits _ _
      exact
        (smallEtalePullbackComp p ((P.commonCover Q).f j.1)).app (cokernel φ) ≪≫
          (smallEtalePullback p).mapIso
            (smallEtalePullback_mapCokernelIso ((P.commonCover Q).f j.1) φ) ≪≫
          smallEtalePullback_mapCokernelIso p g ≪≫
          cokernel.mapIso _ ((ConstSheaf (cover.X j)).map a)
            (finiteLocallyConstantMorphismLeftIso φ P Q j)
            (finiteLocallyConstantMorphismRightIso φ P Q j)
            (finiteLocallyConstantMorphism_commutes φ P Q j) ≪≫
          (PreservesCokernel.iso (ConstSheaf (cover.X j)) a).symm }

theorem isFiniteLocallyConstant_cokernel {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsFiniteLocallyConstant F) (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant (cokernel φ) := by
  obtain ⟨P⟩ := hF
  obtain ⟨Q⟩ := hG
  exact ⟨finiteLocallyConstantCokernelPresentation φ P Q⟩

theorem isFiniteLocallyConstant_extension {X : Scheme.{u}}
    (S : ShortComplex (SmallEtaleAbelianSheaf X)) (hS : S.ShortExact)
    (h₁ : IsFiniteLocallyConstant S.X₁)
    (h₃ : IsFiniteLocallyConstant S.X₃) :
    IsFiniteLocallyConstant S.X₂ := by
  obtain ⟨P₁⟩ := h₁
  obtain ⟨P₃⟩ := h₃
  exact ⟨finiteConstantShortExactMiddle S hS P₁ P₃⟩

end FiniteFields.Etale


