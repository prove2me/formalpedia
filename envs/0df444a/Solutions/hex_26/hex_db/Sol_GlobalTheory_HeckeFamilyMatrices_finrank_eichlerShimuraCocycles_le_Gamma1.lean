-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.finrank_eichlerShimuraCocycles_le_Gamma1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:54.592479+00:00
-- url     : https://prove2.me/submissions/57ce5f40-57c3-468d-98f7-99bf7cfa3d60

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1
import Theorems.hex_08.hex_12.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_torsion_not_mem
import Theorems.hex_4e.hex_0b.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_mul
import Theorems.hex_26.hex_5a.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_one
import Theorems.hex_56.hex_00.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_rho_pow_eq_one
import Theorems.hex_9e.hex_f4.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_zMap_injective
import Theorems.hex_8e.hex_bf.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_closure_S_ST
import Theorems.hex_bb.hex_51.Thm_GlobalTheory_T_finrank_cocycleExtension_le_orderThreeRelation_add
import Theorems.hex_5b.hex_13.Thm_GlobalTheory_T_finrank_cocycles_add_twistedInvariant_le_extension
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_T_finrank_orderThreeRelation_add_twistedInvariant_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_T_finrank_twistedLeftInvariant_mul_of_free_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial
open scoped MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
open CocBound ModularGroup
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (w : ℕ) (hN : 5 ≤ N)
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma1 N) (hfi : Γ.FiniteIndex) :
    FiniteDimensional ℂ (Z1 Γ w) ∧ 12 * Module.finrank ℂ (Z1 Γ w) ≤ (w + 1) * (12 + Γ.index) := by
  have hE : FiniteDimensional ℂ (degreeLT ℂ (w + 1)) := inferInstance
  have hr : Module.finrank ℂ (degreeLT ℂ (w + 1)) = w + 1 := by
    rw [(degreeLTEquiv ℂ (w + 1)).finrank_eq]; simp
  have hS4 : S ^ 4 = 1 := by decide
  have hU6 : (S * T) ^ 6 = 1 := by decide
  have hSU : S ^ 2 = (S * T) ^ 3 := by decide
  have hU3 : ((S * T) ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact hU6
  obtain ⟨-, h4⟩ := GlobalTheory.T.finrank_twistedLeftInvariant_mul_of_free_action Γ S (rho w S) 4 hfi hE (by norm_num) hS4 (rho_pow_eq_one w _ _ hS4)
    (fun x k hk hk' h => (torsion_not_mem N hN x k hk).1 hk' (hΓ h))
  obtain ⟨-, h6⟩ := GlobalTheory.T.finrank_twistedLeftInvariant_mul_of_free_action Γ (S * T) (rho w (S * T)) 6 hfi hE (by norm_num) hU6 (rho_pow_eq_one w _ _ hU6)
    (fun x k hk hk' h => (torsion_not_mem N hN x k hk).2 hk' (hΓ h))
  obtain ⟨f2, h2⟩ := GlobalTheory.T.finrank_twistedLeftInvariant_mul_of_free_action Γ ((S * T) ^ 3) (rho w ((S * T) ^ 3)) 2 hfi hE (by norm_num) hU3
    (rho_pow_eq_one w _ _ hU3) (fun x k hk hk' h => by
      obtain rfl : k = 1 := by omega
      rw [pow_one] at h
      exact (torsion_not_mem N hN x 3 (by norm_num)).2 (by norm_num) (hΓ h))
  obtain ⟨fC, hC⟩ := GlobalTheory.T.finrank_orderThreeRelation_add_twistedInvariant_le Γ (rho w) (S * T) (rho_mul w) (rho_one w) hU6 f2
  obtain ⟨fB, hB⟩ := GlobalTheory.T.finrank_cocycleExtension_le_orderThreeRelation_add Γ (rho w) S (S * T) (rho_mul w) (rho_one w) hSU closure_S_ST hE fC
  obtain ⟨fA, hA⟩ := GlobalTheory.T.finrank_cocycles_add_twistedInvariant_le_extension Γ (rho w) S (rho_mul w) (rho_one w) hS4 fB
  have hZ := LinearMap.finrank_le_finrank_of_injective (zMap_injective Γ w)
  refine ⟨Module.Finite.of_injective _ (zMap_injective Γ w), ?_⟩
  rw [hr] at h4 h6 h2 hB
  have : (w + 1) * (12 + Γ.index) = 12 * (w + 1) + Γ.index * (w + 1) := by ring
  omega
end GlobalTheory.HeckeFamilyMatrices
