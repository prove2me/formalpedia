-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TotFormula_proof_01b3bd21a8e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:17.332029+00:00
-- url     : https://prove2.me/submissions/2e675a42-3654-464b-a0d4-84323733ba6c

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
import Theorems.hex_24.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_intFl_powerSum_mul_562825adfdb6
import Theorems.hex_9b.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_apply_b8947f1326ab
import Theorems.hex_e8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_blockPowerSum_5c278b1e3ef8
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace TotFormula
theorem _root_.solution (hK : RestTerms.FlagIntegralKillsPowerSums.Statement) :
    TotFormula.Statement := by
  intro d τ F Q _ _ hdec
  unfold RestTerms.IsPowerSumDecomposition at hdec
  subst hdec
  have hN := d.two_le_N
  have key : ∀ k ∈ Icc 1 d.N, ∀ σ : Fin d.f,
      intFl d (totalDeriv d τ (RestTerms.blockPowerSum d.f d.N k σ * Q k σ)) =
        if σ = τ then (k : ℚ) * intFl d (RestTerms.blockPowerSum d.f d.N (k - 1) τ * Q k τ)
        else 0 := by
    intro k hk σ
    rw [Finset.mem_Icc] at hk
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      intFl_powerSum_mul hK d hk.1 hk.2, zero_add, totalDeriv_blockPowerSum]
    split_ifs with h
    · subst h
      rw [show Q k σ * (C (k : ℚ) * RestTerms.blockPowerSum d.f d.N (k - 1) σ) =
          (k : ℚ) • (RestTerms.blockPowerSum d.f d.N (k - 1) σ * Q k σ) by
            rw [smul_eq_C_mul]; ring, map_smul, smul_eq_mul]
    · rw [mul_zero, map_zero]
  have h0 : RestTerms.blockPowerSum d.f d.N 0 τ = C (d.N : ℚ) := by
    simp [RestTerms.blockPowerSum]
  unfold totalFl
  rw [← totalDeriv_apply]
  simp only [map_sum]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun σ _ => key k hk σ]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single 1]
  · rw [Nat.sub_self, h0, ← smul_eq_C_mul, map_smul, smul_eq_mul, Nat.cast_one, one_mul]
  · intro k hk hk1
    rw [Finset.mem_Icc] at hk
    rw [intFl_powerSum_mul hK d (k := k - 1) (by omega) (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h
end TotFormula
end GroundTheory.Heights₂.Heights.TheoremB
