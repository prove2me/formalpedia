-- Prove2me | Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
-- name    : FiniteFields_Etale_Stratification
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:11.890523+00:00
-- url     : https://prove2.me/theorems/31d89369-2742-45d3-adb0-52b966ed69b1
-- title:
--   Finite stratifications of a scheme by immersed subschemes
-- statement:
--   Let $X$ be a scheme. A **stratification** of $X$, in the sense of this bundle, is a finite family of schemes $S_i$ with immersions $S_i\to X$ whose images are constructible subsets of $X$, pairwise disjoint, and cover $X$.
--
--   - The identity of $X$ is a stratification with one stratum.
--   - A stratification pulls back along any morphism $Y\to X$, with strata $Y\times_XS_i$.
--   - Two stratifications have a common refinement with strata $S_i\times_XT_j$; each of its strata maps to $S_i$ and to $T_j$ compatibly with the maps to $X$.
--
--   Strata may be empty, and no condition relates the closure of a stratum to the other strata.
-- source:
--   Constructible sets: Stacks Project, chapter Topology, Definition 15.1 (tag 005G), p. 27. Partitions into locally closed constructible pieces are those of the definition of constructible sheaves, Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW), p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite stratifications of a scheme by immersed subschemes -/

open CategoryTheory Limits

namespace FiniteFields.Etale

open AlgebraicGeometry Topology

universe u

noncomputable section

/-- A finite family of immersions into a scheme whose images are constructible, pairwise disjoint and cover the scheme. -/
structure ConstructibleEtaleStratification (X : Scheme.{u}) where

  ι : Type u
  [finite_ι : Finite ι]

  stratum : ι → Scheme.{u}

  map : ∀ i, stratum i ⟶ X
  map_isImmersion : ∀ i, AlgebraicGeometry.IsImmersion (map i)
  range_constructible' : ∀ i, IsConstructible (Set.range (map i))
  pairwise_disjoint' : Pairwise fun i j => Disjoint (Set.range (map i)) (Set.range (map j))
  iUnion_range' : (⋃ i, Set.range (map i)) = Set.univ

namespace ConstructibleEtaleStratification

variable {X Y : Scheme.{u}}

attribute [instance] finite_ι map_isImmersion

theorem range_constructible (S : ConstructibleEtaleStratification X) (i : S.ι) :
    IsConstructible (Set.range (S.map i)) :=
  S.range_constructible' i

theorem pairwise_disjoint (S : ConstructibleEtaleStratification X) :
    Pairwise fun i j => Disjoint (Set.range (S.map i)) (Set.range (S.map j)) :=
  S.pairwise_disjoint'

theorem iUnion_range (S : ConstructibleEtaleStratification X) :
    (⋃ i, Set.range (S.map i)) = Set.univ :=
  S.iUnion_range'

/-- The stratification with one stratum, the scheme itself. -/
def single (X : Scheme.{u}) : ConstructibleEtaleStratification X where
  ι := PUnit
  stratum _ := X
  map _ := 𝟙 X
  map_isImmersion _ := inferInstance
  range_constructible' _ := by
    simp
  pairwise_disjoint' := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  iUnion_range' := by
    ext x
    simp

/-- The pullback of a stratification along a morphism of schemes; its strata are the fibre products with the original strata. -/
def pullback (S : ConstructibleEtaleStratification X) (f : Y ⟶ X) :
    ConstructibleEtaleStratification Y where
  ι := S.ι
  stratum i := Limits.pullback f (S.map i)
  map i := Limits.pullback.fst f (S.map i)
  map_isImmersion i := inferInstance
  range_constructible' i := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
    exact f.isConstructible_preimage (S.range_constructible i)
  pairwise_disjoint' := by
    intro i j hij
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst,
      AlgebraicGeometry.Scheme.Pullback.range_fst]
    exact (S.pairwise_disjoint hij).preimage f
  iUnion_range' := by
    ext y
    simp only [AlgebraicGeometry.Scheme.Pullback.range_fst, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_univ, iff_true]
    have hy : f y ∈ ⋃ i, Set.range (S.map i) := by
      rw [S.iUnion_range]
      exact Set.mem_univ _
    exact Set.mem_iUnion.mp hy

/-- The common refinement of two stratifications; its strata are the fibre products of a stratum of each. -/
def commonRefinement (S T : ConstructibleEtaleStratification X) :
    ConstructibleEtaleStratification X where
  ι := S.ι × T.ι
  stratum ij := Limits.pullback (S.map ij.1) (T.map ij.2)
  map ij := Limits.pullback.fst (S.map ij.1) (T.map ij.2) ≫ S.map ij.1
  map_isImmersion ij := inferInstance
  range_constructible' ij := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst_comp]
    exact (S.range_constructible ij.1).inter (T.range_constructible ij.2)
  pairwise_disjoint' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst_comp,
      AlgebraicGeometry.Scheme.Pullback.range_fst_comp]
    refine Set.disjoint_left.2 ?_
    rintro x ⟨hxi, hxj⟩ ⟨hxi', hxj'⟩
    rcases eq_or_ne i i' with rfl | hii'
    · have hjj' : j ≠ j' := by
        intro h
        apply hij
        cases h
        rfl
      exact Set.disjoint_left.1 (T.pairwise_disjoint hjj') hxj hxj'
    · exact Set.disjoint_left.1 (S.pairwise_disjoint hii') hxi hxi'
  iUnion_range' := by
    ext x
    simp only [Set.mem_iUnion, AlgebraicGeometry.Scheme.Pullback.range_fst_comp,
      Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hxS : x ∈ ⋃ i, Set.range (S.map i) := by
      rw [S.iUnion_range]
      exact Set.mem_univ _
    have hxT : x ∈ ⋃ j, Set.range (T.map j) := by
      rw [T.iUnion_range]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxS
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxT
    exact ⟨(i, j), hi, hj⟩

theorem commonRefinement_refines_left (S T : ConstructibleEtaleStratification X)
    (ij : S.ι × T.ι) :
    ∃ g : (S.commonRefinement T).stratum ij ⟶ S.stratum ij.1,
      g ≫ S.map ij.1 = (S.commonRefinement T).map ij := by
  exact ⟨Limits.pullback.fst (S.map ij.1) (T.map ij.2), rfl⟩

theorem commonRefinement_refines_right (S T : ConstructibleEtaleStratification X)
    (ij : S.ι × T.ι) :
    ∃ g : (S.commonRefinement T).stratum ij ⟶ T.stratum ij.2,
      g ≫ T.map ij.2 = (S.commonRefinement T).map ij := by
  refine ⟨Limits.pullback.snd (S.map ij.1) (T.map ij.2), ?_⟩
  simpa [commonRefinement] using
    (Limits.pullback.condition (f := S.map ij.1) (g := T.map ij.2)).symm

end ConstructibleEtaleStratification

end

end FiniteFields.Etale


