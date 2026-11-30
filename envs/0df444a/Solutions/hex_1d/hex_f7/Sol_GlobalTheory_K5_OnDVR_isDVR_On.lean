-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.isDVR_On
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:17:57.209964+00:00
-- url     : https://prove2.me/submissions/a08f50d7-2176-4c93-acea-7298466e7db1

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Theorems.hex_fb.hex_a2.Thm_GlobalTheory_K5_OnDVR_irreducible_X_pow_sub_param
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_K5_OnDVR_exists_red
import Theorems.hex_d0.hex_0e.Thm_GlobalTheory_K5_OnDVR_dvr_of_generators
import Theorems.hex_8f.hex_d2.Thm_GlobalTheory_K5_OnDVR_adjoin_eq_top_of_basis
import Theorems.hex_5a.hex_dd.Thm_GlobalTheory_K5_OnDVR_aeval_xn
import Theorems.hex_6f.hex_ab.Thm_GlobalTheory_T_completed_laurent_isDVR_statement
import Theorems.hex_cd.hex_e7.Thm_GlobalTheory_T_exists_basis_On_zeta_pow_mul_q_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
    ∃ _ : IsDomain (On p n), IsDiscreteValuationRing (On p n) ∧ Irreducible (xn p n - 1) := by
  intro p hpr n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨_, hdvr, hp⟩ := GlobalTheory.T.completed_laurent_isDVR_statement p
  obtain ⟨b, hb⟩ := GlobalTheory.T.exists_basis_On_zeta_pow_mul_q_pow p (m + 1)
  obtain ⟨φ, hφq, hφp⟩ := exists_red p
  have hpos : 0 < p ^ (m + 1) := pow_pos hpr.out.pos _
  haveI : Module.Finite (O0 p) (On p (m + 1)) := Module.Finite.of_basis b
  haveI : Module.Free (O0 p) (On p (m + 1)) := Module.Free.of_basis b
  haveI : Nontrivial (On p (m + 1)) :=
    nontrivial_of_ne _ _ (b.ne_zero (⟨0, Nat.totient_pos.2 hpos⟩, ⟨0, hpos⟩))
  refine dvr_of_generators (R := O0 p) p m (p ^ (m + 1)) hp
    (FaithfulSMul.algebraMap_injective _ _) (xn p (m + 1)) (yn p (m + 1)) (qO p) ?_ ?_ ?_ φ hφp
    hpos.ne' ?_
  · rw [aeval_xn, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · have : algebraMap (O0 p) (On p (m + 1)) (qO p) =
        Ideal.Quotient.mk (towerIdeal p (m + 1)) (C (C (qO p))) := rfl
    rw [this, yn, ← map_pow, Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · exact adjoin_eq_top_of_basis b _ _ (fun i => (i : ℕ)) (fun j => (j : ℕ)) hb
  · rw [hφq]
    exact irreducible_X_pow_sub_param _ _ hpos
end GlobalTheory.K5.OnDVR
