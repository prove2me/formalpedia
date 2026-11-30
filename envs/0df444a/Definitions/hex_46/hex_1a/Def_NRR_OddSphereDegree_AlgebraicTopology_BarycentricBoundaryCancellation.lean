-- Prove2me | Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:13:27.091632+00:00
-- url     : https://prove2.me/theorems/461a1763-bf80-516d-8e11-0328ea9998fb
-- title:
--   Barycentric Boundary Cancellation
-- statement:
--   Definitions and structural lemmas for Barycentric Boundary Cancellation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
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
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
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
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
noncomputable def cofaceTop (n : ℕ) (k : Fin (n + 2)) : C(Delta n, Delta (n + 1)) :=
  ⟨stdSimplex.map (S := ℝ) (Fin.succAbove k), stdSimplex.continuous_map _⟩
theorem extendLastPerm_castSucc {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    extendLastPerm ρ (Fin.castSucc t) = Fin.castSucc (ρ t) := by
  have h := Equiv.Perm.viaFintypeEmbedding_apply_image ρ Fin.castSuccOrderEmb.toEmbedding t
  exact h
theorem extendLastPerm_lastVertex {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) :
    extendLastPerm ρ (lastVertex n) = lastVertex n := by
  have hmem : (lastVertex n) ∉ Set.range (Fin.castSuccOrderEmb (n := n + 1)).toEmbedding := by
    rw [Set.mem_range]
    rintro ⟨t, ht⟩
    have : (Fin.castSucc t : Fin (n + 2)) = lastVertex n := ht
    have hval := congrArg Fin.val this
    simp [lastVertex] at hval
    omega
  have h := Equiv.Perm.viaFintypeEmbedding_apply_notMem_range ρ
    Fin.castSuccOrderEmb.toEmbedding hmem
  exact h
theorem lastFaceMap_apply_last {n : ℕ} (j : Fin (n + 2)) (ρ : Equiv.Perm (Fin (n + 1))) :
    ((extendLastPerm ρ).trans (insertLastPerm j)) (lastVertex n) = j := by
  rw [Equiv.trans_apply, extendLastPerm_lastVertex, insertLastPerm_last]
theorem lastFaceMap_apply_castSucc {n : ℕ} (j : Fin (n + 2)) (ρ : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 1)) :
    ((extendLastPerm ρ).trans (insertLastPerm j)) (Fin.castSucc t) = j.succAbove (ρ t) := by
  rw [Equiv.trans_apply, extendLastPerm_castSucc, insertLastPerm_castSucc]
noncomputable def lastFaceMap (n : ℕ) :
    (Fin (n + 2) × Equiv.Perm (Fin (n + 1))) → Equiv.Perm (Fin (n + 2)) :=
  fun p => (extendLastPerm p.2).trans (insertLastPerm p.1)
theorem lastFaceMap_injective (n : ℕ) : Function.Injective (lastFaceMap n) := by
  rintro ⟨j, ρ⟩ ⟨j', ρ'⟩ h
  simp only [lastFaceMap] at h
  have hj : j = j' := by
    have h1 : ((extendLastPerm ρ).trans (insertLastPerm j)) (lastVertex n)
        = ((extendLastPerm ρ').trans (insertLastPerm j')) (lastVertex n) := by rw [h]
    rwa [lastFaceMap_apply_last, lastFaceMap_apply_last] at h1
  subst hj
  have hρ : ρ = ρ' := by
    apply Equiv.ext
    intro t
    have h2 : ((extendLastPerm ρ).trans (insertLastPerm j)) (Fin.castSucc t)
        = ((extendLastPerm ρ').trans (insertLastPerm j)) (Fin.castSucc t) := by rw [h]
    rw [lastFaceMap_apply_castSucc, lastFaceMap_apply_castSucc] at h2
    exact Fin.succAbove_right_injective h2
  subst hρ
  rfl
noncomputable def lastFaceEquiv (n : ℕ) :
    (Fin (n + 2) × Equiv.Perm (Fin (n + 1))) ≃ Equiv.Perm (Fin (n + 2)) :=
  Equiv.ofBijective (lastFaceMap n) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨lastFaceMap_injective n, ?_⟩
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ (n + 1)])
end AffineBarycentricSubdivision
end SphereOddDegree


