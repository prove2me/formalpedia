-- Prove2me | Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T14:15:00.25029+00:00
-- url     : https://prove2.me/theorems/f215dbfc-13a0-5c98-9c89-cfcec5140651
-- title:
--   Small Chain Complex
-- statement:
--   Definitions and structural lemmas for Small Chain Complex, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainComplex.lean

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_ac.hex_f0.Thm_SphereOddDegree_chainGenerator_mem_smallChainSubmodule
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
import Theorems.hex_86.hex_b3.Thm_SphereOddDegree_singularBoundary_maps_smallChainSubmodule
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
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


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
noncomputable def smallBoundary (R : Type) [CommRing R] (X : TopCat.{0})
    (𝒰 : OpenCoverData X) (n : ℕ) :
    ModuleCat.of R (smallChainSubmodule R X 𝒰 (n + 1)) ⟶
      ModuleCat.of R (smallChainSubmodule R X 𝒰 n) :=
  ModuleCat.ofHom
    ((singularBoundary R X n).hom.restrict (singularBoundary_maps_smallChainSubmodule n))
@[simp] theorem smallBoundary_hom_apply
    {𝒰 : OpenCoverData X} (n : ℕ) (c : smallChainSubmodule R X 𝒰 (n + 1)) :
    ((smallBoundary R X 𝒰 n).hom c : singularChainGroup R X n)
      = (singularBoundary R X n).hom (c : singularChainGroup R X (n + 1)) := by
  rfl
theorem smallBoundary_comp_smallBoundary
    {𝒰 : OpenCoverData X} (n : ℕ) :
    smallBoundary R X 𝒰 (n + 1) ≫ smallBoundary R X 𝒰 n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  show (singularBoundary R X n).hom ((singularBoundary R X (n + 1)).hom (c : singularChainGroup R X (n + 2))) = 0
  have h := (singularChainComplex R X).d_comp_d (n + 2) (n + 1) n
  have happ := congrArg (fun (m : (singularChainComplex R X).X (n + 2) ⟶ (singularChainComplex R X).X n) => m.hom (c : singularChainGroup R X (n + 2))) h
  exact happ
noncomputable def smallChainComplex (R : Type) [CommRing R] (X : TopCat.{0})
    (𝒰 : OpenCoverData X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (smallChainSubmodule R X 𝒰 n))
    (fun n => smallBoundary R X 𝒰 n)
    (fun n => smallBoundary_comp_smallBoundary n)
@[simp] theorem smallChainComplex_X
    {𝒰 : OpenCoverData X} (n : ℕ) :
    (smallChainComplex R X 𝒰).X n = ModuleCat.of R (smallChainSubmodule R X 𝒰 n) :=
  rfl
@[simp] theorem smallChainComplex_d
    {𝒰 : OpenCoverData X} (n : ℕ) :
    (smallChainComplex R X 𝒰).d (n + 1) n = smallBoundary R X 𝒰 n :=
  @ChainComplex.of_d (ModuleCat.{0} R) _ _ ℕ _ _ _
    (fun n => ModuleCat.of R (smallChainSubmodule R X 𝒰 n))
    (fun n => smallBoundary R X 𝒰 n) n
noncomputable def smallGenerator {𝒰 : OpenCoverData X} {n : ℕ}
    (σ : singularSimplices X n) (hσ : IsSmallSimplex 𝒰 σ) :
    smallChainSubmodule R X 𝒰 n :=
  ⟨chainGenerator R X n σ, chainGenerator_mem_smallChainSubmodule hσ⟩
@[simp] theorem smallGenerator_val {𝒰 : OpenCoverData X} {n : ℕ}
    (σ : singularSimplices X n) (hσ : IsSmallSimplex 𝒰 σ) :
    ((smallGenerator (R := R) σ hσ) : singularChainGroup R X n) = chainGenerator R X n σ :=
  rfl
noncomputable def smallChainsInclusion (R : Type) [CommRing R] (X : TopCat.{0})
    (𝒰 : OpenCoverData X) : smallChainComplex R X 𝒰 ⟶ singularChainComplex R X where
  f n := ModuleCat.ofHom (smallChainSubmodule R X 𝒰 n).subtype
  comm' i j hij := by
    subst hij
    rw [smallChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
end SphereOddDegree


