-- Prove2me | Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
-- name    : FiniteFields_Etale_ConstructibleSerre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:30:50.187375+00:00
-- url     : https://prove2.me/theorems/ac32b492-1378-458a-b7e6-9e2c3544b54a
-- title:
--   Constructible torsion sheaves on the small étale site
-- statement:
--   Let $X$ be a scheme. An abelian étale sheaf $F$ on $X$ is called **constructible torsion** here if, for every affine open $U\subseteq X$, there is a finite stratification of $U$ by immersed subschemes with constructible, pairwise disjoint images covering $U$, such that the restriction of $F$ to each stratum is finite locally constant.
--
--   - If $F$ is finite locally constant on the strata of one stratification, it is so on the strata of any common refinement with another.
--   - The property is invariant under isomorphism and holds for the zero sheaf.
--   - Kernels and cokernels of morphisms between constructible torsion sheaves are constructible torsion; so are extensions.
--   - Hence the property is closed under isomorphisms, kernels, cokernels, extensions and finite products, and the full subcategory of constructible torsion sheaves is abelian.
--
--   The name follows the source: "torsion" refers to the finite coefficient groups on the strata; no separate torsion condition is imposed. Auxiliary constructions (flattening a stratification of strata, the partition attached to a finite affine cover) are included.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW), p. 116, and Lemma 71.6 (tag 03RZ), p. 118. The module follows SGA 4, Exposé IX, Définition 2.3, which was not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion sheaves on the small étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace FiniteFields.Etale

open AlgebraicGeometry Topology

universe u

private structure AffineFactorCover {X Y : Scheme.{u}} (q : Y ⟶ X) where
  n : ℕ
  source : Fin n → Y.affineOpens
  target : Fin n → X.affineOpens
  source_le : ∀ i, source i ≤ q ⁻¹ᵁ target i
  iUnion_source : (⋃ i, (source i : Set Y)) = Set.univ

namespace AffineFactorCover

variable {X Y : Scheme.{u}} {q : Y ⟶ X} (C : AffineFactorCover q)

private def previous (i : Fin C.n) : Y.Opens :=
  ⨆ j : {j : Fin C.n // j < i}, (C.source j.1).1

private def pieceClosed (i : Fin C.n) :
    TopologicalSpace.Closeds (C.source i).1.toScheme where
  carrier := (C.source i).1.ι ⁻¹' ((C.previous i : Set Y)ᶜ)
  isClosed' := (C.previous i).2.isClosed_compl.preimage
    (C.source i).1.ι.continuous

private noncomputable def pieceIdeal (i : Fin C.n) :
    (C.source i).1.toScheme.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (C.pieceClosed i)

private noncomputable def pieceMap (i : Fin C.n) :
    (C.pieceIdeal i).subscheme ⟶ Y :=
  (C.pieceIdeal i).subschemeι ≫ (C.source i).1.ι

private noncomputable def sourceToTarget (i : Fin C.n) :
    (C.source i).1.toScheme ⟶ (C.target i).1.toScheme :=
  IsOpenImmersion.lift (C.target i).1.ι ((C.source i).1.ι ≫ q) (by
    rw [Set.range_subset_iff, Scheme.Opens.range_ι]
    intro z
    change q z.1 ∈ (C.target i : Set X)
    exact C.source_le i z.2)

private noncomputable def pieceToTarget (i : Fin C.n) :
    (C.pieceIdeal i).subscheme ⟶ (C.target i).1.toScheme :=
  (C.pieceIdeal i).subschemeι ≫ C.sourceToTarget i

private lemma range_pieceMap (i : Fin C.n) :
    Set.range (C.pieceMap i) =
      (C.source i : Set Y) \ (C.previous i : Set Y) := by
  rw [pieceMap, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.IdealSheafData.range_subschemeι]
  change (C.source i).1.ι ''
    (Scheme.IdealSheafData.vanishingIdeal (C.pieceClosed i)).support = _
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  change (C.source i).1.ι '' ((C.source i).1.ι ⁻¹' ((C.previous i : Set Y)ᶜ)) = _
  rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  ext y
  simp [and_comm]

private noncomputable def partition [IsAffine Y] : ConstructibleEtaleStratification Y := by
  classical
  exact {
    ι := ULift.{u} (Fin C.n)
    stratum := fun i => (C.pieceIdeal i.down).subscheme
    map := fun i => C.pieceMap i.down
    map_isImmersion := fun i => by
      dsimp only [pieceMap]
      infer_instance
    range_constructible' := fun i => by
      rw [C.range_pieceMap]
      apply IsConstructible.sdiff
      · exact (C.source i.down).2.isCompact.isConstructible (C.source i.down).1.2
      · rw [previous, TopologicalSpace.Opens.coe_iSup]
        exact IsConstructible.iUnion fun j =>
          (C.source j.1).2.isCompact.isConstructible (C.source j.1).1.2
    pairwise_disjoint' := by
      intro i j hij
      rw [C.range_pieceMap, C.range_pieceMap]
      refine Set.disjoint_left.2 ?_
      intro y hyi hyj
      have hij' : i.down ≠ j.down := by
        intro h
        apply hij
        cases i
        cases j
        simp_all
      rcases lt_or_gt_of_ne hij' with hlt | hgt
      · apply hyj.2
        rw [previous, TopologicalSpace.Opens.coe_iSup]
        exact Set.mem_iUnion.mpr ⟨⟨i.down, hlt⟩, hyi.1⟩
      · apply hyi.2
        rw [previous, TopologicalSpace.Opens.coe_iSup]
        exact Set.mem_iUnion.mpr ⟨⟨j.down, hgt⟩, hyj.1⟩
    iUnion_range' := by
      rw [Set.eq_univ_iff_forall]
      intro y
      have hy : ∃ i, y ∈ (C.source i : Set Y) := by
        have : y ∈ ⋃ i, (C.source i : Set Y) := by rw [C.iUnion_source]; trivial
        exact Set.mem_iUnion.mp this
      let s : Finset (Fin C.n) := Finset.univ.filter fun i => y ∈ (C.source i : Set Y)
      have hs : s.Nonempty := by
        obtain ⟨i, hi⟩ := hy
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i := s.min' hs
      apply Set.mem_iUnion.mpr
      refine ⟨ULift.up i, C.range_pieceMap i ▸ ⟨?_, ?_⟩⟩
      · exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
      · intro hyPrevious
        rw [previous, TopologicalSpace.Opens.coe_iSup] at hyPrevious
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyPrevious
        have hjmem : j.1 ∈ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact (not_lt_of_ge (Finset.min'_le s j.1 hjmem)) j.2 }

end AffineFactorCover

/-- The stratification obtained from a stratification and a stratification of each of its strata, when the composite strata have constructible images. -/
private noncomputable def flattenStratifications {Y : Scheme.{u}}
    (P : ConstructibleEtaleStratification Y)
    (T : ∀ i : P.ι, ConstructibleEtaleStratification (P.stratum i))
    (hconstructible : ∀ (i : P.ι) (j : (T i).ι),
      IsConstructible (Set.range ((T i).map j ≫ P.map i))) :
    ConstructibleEtaleStratification Y where
  ι := Σ i : P.ι, (T i).ι
  stratum ij := (T ij.1).stratum ij.2
  map ij := (T ij.1).map ij.2 ≫ P.map ij.1
  map_isImmersion _ := inferInstance
  range_constructible' ij := hconstructible ij.1 ij.2
  pairwise_disjoint' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro y ⟨x, rfl⟩ ⟨x', hxx'⟩
    simp only [Scheme.Hom.comp_apply] at hxx' ⊢
    rcases eq_or_ne i i' with rfl | hii'
    · have hlocal : (T i).map j x = (T i).map j' x' :=
        (P.map i).isEmbedding.injective hxx'.symm
      have hjj' : j ≠ j' := by
        intro h
        apply hij
        cases h
        rfl
      exact Set.disjoint_left.1 ((T i).pairwise_disjoint hjj')
        ⟨x, rfl⟩ ⟨x', hlocal.symm⟩
    · exact Set.disjoint_left.1 (P.pairwise_disjoint hii')
        ⟨(T i).map j x, rfl⟩ ⟨(T i').map j' x', hxx'⟩
  iUnion_range' := by
    rw [Set.eq_univ_iff_forall]
    intro y
    have hyP : y ∈ ⋃ i, Set.range (P.map i) := by rw [P.iUnion_range]; trivial
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hyP
    have hxT : x ∈ ⋃ j, Set.range ((T i).map j) := by rw [(T i).iUnion_range]; trivial
    obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hxT
    exact Set.mem_iUnion.mpr ⟨⟨i, j⟩, ⟨z, rfl⟩⟩

/-- On every affine open, the sheaf is finite locally constant on the strata of some finite stratification by immersed subschemes with constructible images. -/
def IsConstructibleTorsion {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ U : X.affineOpens,
    ∃ S : ConstructibleEtaleStratification U.1.toScheme,
      ∀ i : S.ι,
        IsFiniteLocallyConstant
          ((smallEtalePullback (S.map i)).obj
            ((smallEtalePullback U.1.ι).obj F))

private theorem finiteLocallyConstant_of_refinement
    {X : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    {S T : ConstructibleEtaleStratification X}
    (hS : ∀ i : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F))
    (ij : (S.commonRefinement T).ι) :
    IsFiniteLocallyConstant
      ((smallEtalePullback ((S.commonRefinement T).map ij)).obj F) := by
  obtain ⟨g, hg⟩ := S.commonRefinement_refines_left T ij
  have h := isFiniteLocallyConstant_pullback g (hS ij.1)
  rw [← hg]
  exact (isFiniteLocallyConstant_iso
    ((smallEtalePullbackComp g (S.map ij.1)).app F)).mpr h

private theorem finiteLocallyConstant_of_refinement_right
    {X : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    {S T : ConstructibleEtaleStratification X}
    (hT : ∀ i : T.ι, IsFiniteLocallyConstant ((smallEtalePullback (T.map i)).obj F))
    (ij : (S.commonRefinement T).ι) :
    IsFiniteLocallyConstant
      ((smallEtalePullback ((S.commonRefinement T).map ij)).obj F) := by
  obtain ⟨g, hg⟩ := S.commonRefinement_refines_right T ij
  have h := isFiniteLocallyConstant_pullback g (hT ij.2)
  rw [← hg]
  exact (isFiniteLocallyConstant_iso
    ((smallEtalePullbackComp g (T.map ij.2)).app F)).mpr h

theorem isConstructibleTorsion_iso {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) :
    IsConstructibleTorsion F ↔ IsConstructibleTorsion G := by
  constructor
  · intro hF U
    obtain ⟨S, hS⟩ := hF U
    refine ⟨S, fun i => ?_⟩
    exact (isFiniteLocallyConstant_iso
      ((smallEtalePullback (S.map i)).mapIso
        ((smallEtalePullback U.1.ι).mapIso e))).mp (hS i)
  · intro hG U
    obtain ⟨S, hS⟩ := hG U
    refine ⟨S, fun i => ?_⟩
    exact (isFiniteLocallyConstant_iso
      ((smallEtalePullback (S.map i)).mapIso
        ((smallEtalePullback U.1.ι).mapIso e.symm))).mp (hS i)

theorem isConstructibleTorsion_zero (X : Scheme.{u}) :
    IsConstructibleTorsion (0 : SmallEtaleAbelianSheaf X) := by
  intro U
  let S := ConstructibleEtaleStratification.single U.1.toScheme
  refine ⟨S, fun i => ?_⟩
  let e :
      (smallEtalePullback (S.map i)).obj
          ((smallEtalePullback U.1.ι).obj (0 : SmallEtaleAbelianSheaf X)) ≅
        (0 : SmallEtaleAbelianSheaf (S.stratum i)) :=
    (smallEtalePullback (S.map i)).mapIso
        ((smallEtalePullback U.1.ι).mapZeroObject) ≪≫
      (smallEtalePullback (S.map i)).mapZeroObject
  exact (isFiniteLocallyConstant_iso e).mpr
    (isFiniteLocallyConstant_zero (S.stratum i))

theorem isConstructibleTorsion_kernel {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion (kernel φ) := by
  intro U
  obtain ⟨S, hS⟩ := hF U
  obtain ⟨T, hT⟩ := hG U
  let R := S.commonRefinement T
  refine ⟨R, fun ij => ?_⟩
  let ψ := (smallEtalePullback U.1.ι).map φ
  let χ := (smallEtalePullback (R.map ij)).map ψ
  have hRF : IsFiniteLocallyConstant
      ((smallEtalePullback (R.map ij)).obj ((smallEtalePullback U.1.ι).obj F)) :=
    finiteLocallyConstant_of_refinement hS ij
  have hRG : IsFiniteLocallyConstant
      ((smallEtalePullback (R.map ij)).obj ((smallEtalePullback U.1.ι).obj G)) :=
    finiteLocallyConstant_of_refinement_right hT ij
  have hK : IsFiniteLocallyConstant (kernel χ) :=
    isFiniteLocallyConstant_kernel χ hRF hRG
  let e :
      (smallEtalePullback (R.map ij)).obj
          ((smallEtalePullback U.1.ι).obj (kernel φ)) ≅ kernel χ :=
    (smallEtalePullback (R.map ij)).mapIso
        (smallEtalePullback_mapKernelIso U.1.ι φ) ≪≫
      smallEtalePullback_mapKernelIso (R.map ij) ψ
  exact (isFiniteLocallyConstant_iso e).mpr hK

theorem isConstructibleTorsion_cokernel {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion (cokernel φ) := by
  intro U
  obtain ⟨S, hS⟩ := hF U
  obtain ⟨T, hT⟩ := hG U
  let R := S.commonRefinement T
  refine ⟨R, fun ij => ?_⟩
  let ψ := (smallEtalePullback U.1.ι).map φ
  let χ := (smallEtalePullback (R.map ij)).map ψ
  have hRF : IsFiniteLocallyConstant
      ((smallEtalePullback (R.map ij)).obj ((smallEtalePullback U.1.ι).obj F)) :=
    finiteLocallyConstant_of_refinement hS ij
  have hRG : IsFiniteLocallyConstant
      ((smallEtalePullback (R.map ij)).obj ((smallEtalePullback U.1.ι).obj G)) :=
    finiteLocallyConstant_of_refinement_right hT ij
  have hC : IsFiniteLocallyConstant (cokernel χ) :=
    isFiniteLocallyConstant_cokernel χ hRF hRG
  let e :
      (smallEtalePullback (R.map ij)).obj
          ((smallEtalePullback U.1.ι).obj (cokernel φ)) ≅ cokernel χ :=
    (smallEtalePullback (R.map ij)).mapIso
        (smallEtalePullback_mapCokernelIso U.1.ι φ) ≪≫
      smallEtalePullback_mapCokernelIso (R.map ij) ψ
  exact (isFiniteLocallyConstant_iso e).mpr hC

theorem isConstructibleTorsion_extension {X : Scheme.{u}}
    (K : ShortComplex (SmallEtaleAbelianSheaf X)) (hK : K.ShortExact)
    (h₁ : IsConstructibleTorsion K.X₁)
    (h₃ : IsConstructibleTorsion K.X₃) :
    IsConstructibleTorsion K.X₂ := by
  intro U
  obtain ⟨S, hS⟩ := h₁ U
  obtain ⟨T, hT⟩ := h₃ U
  let R := S.commonRefinement T
  refine ⟨R, fun ij => ?_⟩
  have hR₁ : IsFiniteLocallyConstant
      ((smallEtalePullback (R.map ij)).obj ((smallEtalePullback U.1.ι).obj K.X₁)) :=
    finiteLocallyConstant_of_refinement hS ij
  have hR₃ : IsFiniteLocallyConstant
      ((smallEtalePullback (R.map ij)).obj ((smallEtalePullback U.1.ι).obj K.X₃)) :=
    finiteLocallyConstant_of_refinement_right hT ij
  have hKU : (K.map (smallEtalePullback U.1.ι)).ShortExact :=
    smallEtalePullback_map_shortExact U.1.ι hK
  have hKR :
      ((K.map (smallEtalePullback U.1.ι)).map
        (smallEtalePullback (R.map ij))).ShortExact :=
    smallEtalePullback_map_shortExact (R.map ij) hKU
  exact isFiniteLocallyConstant_extension _ hKR hR₁ hR₃

instance isConstructibleTorsion_isClosedUnderIsomorphisms (X : Scheme.{u}) :
    CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms
      ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
        CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X)) := by
  constructor
  intro A B e hA
  exact (isConstructibleTorsion_iso e).mp hA

instance isConstructibleTorsion_containsZero (X : Scheme.{u}) :
    CategoryTheory.ObjectProperty.ContainsZero
      ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
        CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X)) := by
  constructor
  exact ⟨0, isZero_zero _, isConstructibleTorsion_zero X⟩

instance isConstructibleTorsion_isClosedUnderKernels (X : Scheme.{u}) :
    CategoryTheory.ObjectProperty.IsClosedUnderKernels
      ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
        CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X)) := by
  constructor
  rintro Z ⟨f, k, hk, ⟨hA, hB⟩⟩
  have hK := isConstructibleTorsion_kernel f hA hB
  exact (isConstructibleTorsion_iso
    (hk.conePointUniqueUpToIso (kernelIsKernel f))).mpr hK

instance isConstructibleTorsion_isClosedUnderCokernels (X : Scheme.{u}) :
    CategoryTheory.ObjectProperty.IsClosedUnderCokernels
      ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
        CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X)) := by
  constructor
  rintro Z ⟨f, k, hk, ⟨hA, hB⟩⟩
  have hK := isConstructibleTorsion_cokernel f hA hB
  exact (isConstructibleTorsion_iso
    (hk.coconePointUniqueUpToIso (cokernelIsCokernel f))).mpr hK

instance isConstructibleTorsion_isClosedUnderExtensions (X : Scheme.{u}) :
    CategoryTheory.ObjectProperty.IsClosedUnderExtensions
      ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
        CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X)) where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    isConstructibleTorsion_extension _ hS h₁ h₃

noncomputable instance isConstructibleTorsion_isClosedUnderFiniteProducts (X : Scheme.{u}) :
    CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts
      ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
        CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X)) := by
  let P : CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X) :=
    IsConstructibleTorsion
  letI : P.IsClosedUnderBinaryProducts :=
    CategoryTheory.ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
      rintro Z ⟨F, hF⟩
      let A := F.obj ⟨WalkingPair.left⟩
      let B := F.obj ⟨WalkingPair.right⟩
      have hA : P A := hF ⟨WalkingPair.left⟩
      have hB : P B := hF ⟨WalkingPair.right⟩
      have hAB : P (A ⊞ B) := P.prop_biprod hA hB
      let e : limit F ≅ A ⊞ B :=
        HasLimit.isoOfNatIso (diagramIsoPair F) ≪≫ (biprod.isoProd A B).symm
      exact P.prop_of_iso e.symm hAB)
  exact CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The full subcategory of constructible torsion abelian étale sheaves. -/
abbrev ConstructibleTorsionSheaf (X : Scheme.{u}) :=
  CategoryTheory.ObjectProperty.FullSubcategory
    ((fun F : SmallEtaleAbelianSheaf X => IsConstructibleTorsion F) :
      CategoryTheory.ObjectProperty (SmallEtaleAbelianSheaf X))

/-- The category of constructible torsion abelian étale sheaves is abelian. -/
noncomputable instance constructibleTorsionSheaf_abelian (X : Scheme.{u}) :
    Abelian (ConstructibleTorsionSheaf X) := inferInstance

end FiniteFields.Etale


