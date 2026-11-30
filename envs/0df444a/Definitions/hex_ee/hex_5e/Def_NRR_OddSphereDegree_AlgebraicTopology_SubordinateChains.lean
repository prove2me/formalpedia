-- Prove2me | Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T14:38:34.189679+00:00
-- url     : https://prove2.me/theorems/ee5e1be1-00fe-5b92-8110-0f5eb645bd81
-- title:
--   Subordinate Chains
-- statement:
--   Definitions and structural lemmas for Subordinate Chains, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubordinateChains.lean

import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Mathlib
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_e3.hex_80.Thm_SphereOddDegree_AffineBarycentricSubdivision_faceSimplex_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_af.hex_56.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_chainGenerator_formula
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_d9.hex_77.Thm_SphereOddDegree_IsSmallSimplex_comp_of_range_subset
import Theorems.hex_af.hex_1b.Thm_SphereOddDegree_IsSmallSimplex_face
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
def IsSubordinate (S : Set X) {n : ℕ} (σ : singularSimplices X n) : Prop :=
  Set.range (mvSimplexMap σ) ⊆ S
theorem IsSubordinate.mono {S T : Set X} {n : ℕ} {σ : singularSimplices X n}
    (hσ : IsSubordinate S σ) (h : S ⊆ T) : IsSubordinate T σ :=
  hσ.trans h
theorem IsSubordinate.comp_of_range_subset {S : Set X} {m n : ℕ}
    {σ : singularSimplices X n} {τ : singularSimplices X m}
    (φ : C(Delta m, Delta n))
    (hcomp : mvSimplexMap τ = (mvSimplexMap σ).comp φ)
    (hσ : IsSubordinate S σ) :
    IsSubordinate S τ := by
  refine (?_ : Set.range (mvSimplexMap τ) ⊆ Set.range (mvSimplexMap σ)).trans hσ
  rw [hcomp]
  rintro _ ⟨y, rfl⟩
  exact ⟨φ y, rfl⟩
theorem IsSubordinate.face {S : Set X} {n : ℕ}
    {σ : singularSimplices X (n + 1)} (hσ : IsSubordinate S σ) (i : Fin (n + 2)) :
    IsSubordinate S (AlexanderWhitney.faceSimplex X n i σ) :=
  hσ.comp_of_range_subset (cofaceTop n i) (faceSimplex_continuousMap X n i σ)
theorem IsSubordinate.isSmallSimplex {𝒰 : OpenCoverData X} {S : Set X}
    (hS : S ∈ 𝒰.sets) {n : ℕ} {σ : singularSimplices X n}
    (hσ : IsSubordinate S σ) : IsSmallSimplex 𝒰 σ :=
  ⟨S, hS, hσ⟩
noncomputable def subChainSubmodule
    (R : Type) [CommRing R] (X : TopCat.{0}) (S : Set X) (n : ℕ) :
    Submodule R (singularChainGroup R X n) :=
  Submodule.span R
    {c | ∃ σ : singularSimplices X n, IsSubordinate S σ ∧ chainGenerator R X n σ = c}
theorem chainGenerator_mem_subChainSubmodule
    {S : Set X} {n : ℕ} {σ : singularSimplices X n}
    (hσ : IsSubordinate S σ) :
    chainGenerator R X n σ ∈ subChainSubmodule R X S n :=
  Submodule.subset_span ⟨σ, hσ, rfl⟩
theorem subChainSubmodule_mono {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    subChainSubmodule R X S n ≤ subChainSubmodule R X T n := by
  apply Submodule.span_mono
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ.mono h, rfl⟩
theorem subChainSubmodule_le_smallChainSubmodule {𝒰 : OpenCoverData X} {S : Set X}
    (hS : S ∈ 𝒰.sets) (n : ℕ) :
    subChainSubmodule R X S n ≤ smallChainSubmodule R X 𝒰 n := by
  apply Submodule.span_mono
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ.isSmallSimplex hS, rfl⟩
theorem singularBoundary_maps_subChainSubmodule
    {S : Set X} (n : ℕ) :
    ∀ c ∈ subChainSubmodule R X S (n + 1),
      (singularBoundary R X n).hom c ∈ subChainSubmodule R X S n := by
  intro c hc
  have hle : subChainSubmodule R X S (n + 1)
      ≤ Submodule.comap (singularBoundary R X n).hom (subChainSubmodule R X S n) := by
    rw [subChainSubmodule, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, singularBoundary_chainGenerator_formula]
    refine Submodule.sum_mem _ ?_
    intro i _
    refine Submodule.smul_mem _ _ ?_
    exact chainGenerator_mem_subChainSubmodule (hσ.face i)
  exact hle hc
noncomputable def subBoundary (R : Type) [CommRing R] (X : TopCat.{0})
    (S : Set X) (n : ℕ) :
    ModuleCat.of R (subChainSubmodule R X S (n + 1)) ⟶
      ModuleCat.of R (subChainSubmodule R X S n) :=
  ModuleCat.ofHom
    ((singularBoundary R X n).hom.restrict (singularBoundary_maps_subChainSubmodule n))
@[simp] theorem subBoundary_hom_apply
    {S : Set X} (n : ℕ) (c : subChainSubmodule R X S (n + 1)) :
    ((subBoundary R X S n).hom c : singularChainGroup R X n)
      = (singularBoundary R X n).hom (c : singularChainGroup R X (n + 1)) :=
  rfl
theorem subBoundary_comp_subBoundary
    {S : Set X} (n : ℕ) :
    subBoundary R X S (n + 1) ≫ subBoundary R X S n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  show (singularBoundary R X n).hom ((singularBoundary R X (n + 1)).hom (c : singularChainGroup R X (n + 2))) = 0
  have h := (singularChainComplex R X).d_comp_d (n + 2) (n + 1) n
  have happ := congrArg (fun (m : (singularChainComplex R X).X (n + 2) ⟶ (singularChainComplex R X).X n) => m.hom (c : singularChainGroup R X (n + 2))) h
  exact happ
noncomputable def subChainComplex (R : Type) [CommRing R] (X : TopCat.{0})
    (S : Set X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (subChainSubmodule R X S n))
    (fun n => subBoundary R X S n)
    (fun n => subBoundary_comp_subBoundary n)
@[simp] theorem subChainComplex_X
    {S : Set X} (n : ℕ) :
    (subChainComplex R X S).X n = ModuleCat.of R (subChainSubmodule R X S n) :=
  rfl
@[simp] theorem subChainComplex_d
    {S : Set X} (n : ℕ) :
    (subChainComplex R X S).d (n + 1) n = subBoundary R X S n :=
  @ChainComplex.of_d (ModuleCat.{0} R) _ _ ℕ _ _ _
    (fun n => ModuleCat.of R (subChainSubmodule R X S n))
    (fun n => subBoundary R X S n) n
noncomputable def subChainInclusion (S T : Set X) (h : S ⊆ T) :
    subChainComplex R X S ⟶ subChainComplex R X T where
  f n := ModuleCat.ofHom (Submodule.inclusion (subChainSubmodule_mono h n))
  comm' i j hij := by
    subst hij
    rw [subChainComplex_d, subChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
@[simp] theorem subChainInclusion_f_apply
    {S T : Set X} (h : S ⊆ T) (n : ℕ) (c : subChainSubmodule R X S n) :
    (((subChainInclusion S T h).f n).hom c).val = (c : singularChainGroup R X n) :=
  rfl
noncomputable def subChainToSmall (𝒰 : OpenCoverData X) (S : Set X) (hS : S ∈ 𝒰.sets) :
    subChainComplex R X S ⟶ smallChainComplex R X 𝒰 where
  f n := ModuleCat.ofHom (Submodule.inclusion (subChainSubmodule_le_smallChainSubmodule hS n))
  comm' i j hij := by
    subst hij
    rw [subChainComplex_d, smallChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
end SphereOddDegree


