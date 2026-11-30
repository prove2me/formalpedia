-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_exists_intFl_eq_one_efb938c0ce1e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:21.825191+00:00
-- url     : https://prove2.me/submissions/274e987b-3509-4d7e-8ac7-fcef1a35e417

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_40.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermC
import Theorems.hex_70.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_flagNormalisation_ne_zero_5ed847d35eb4
import Theorems.hex_e8.hex_34.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_blockVandermonde_pos_2b3d8c4d78c1
import Theorems.hex_be.hex_42.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagVandermondeHomogeneous_proof_4d4b970bab40
import Theorems.hex_e3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_VandermondeOfHomogeneous_proof_eb784eab83eb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) :
    ∃ Q : XPoly d, Q.IsHomogeneous d.D ∧ intFl d Q = 1 := by
  set Δ : XPoly d := RestTerms.blockVandermonde d.f d.N
  have hΔ : Δ.IsHomogeneous d.D := RestTerms.FlagVandermondeHomogeneous.proof d.f d.N
  have hval : intFl d Δ = flagNormalisation d.f d.N * RestTerms.flagIntegral d.f d.N Δ := rfl
  have hc : intFl d Δ ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (flagNormalisation_ne_zero _ _)
      (flagIntegral_blockVandermonde_pos d.f d.N).ne'
  refine ⟨(intFl d Δ)⁻¹ • Δ, ?_, ?_⟩
  · have hm : Δ ∈ homogeneousSubmodule (Idx d) ℚ d.D := (mem_homogeneousSubmodule _ _).mpr hΔ
    exact (mem_homogeneousSubmodule _ _).mp (Submodule.smul_mem _ _ hm)
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc]
end GroundTheory.Heights₂.Heights.TheoremB
