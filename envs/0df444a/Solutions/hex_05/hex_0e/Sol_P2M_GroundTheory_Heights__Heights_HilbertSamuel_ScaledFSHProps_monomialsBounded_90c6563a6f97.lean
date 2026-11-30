-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_monomialsBounded_90c6563a6f97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:23.347134+00:00
-- url     : https://prove2.me/submissions/c0c0ce44-5c41-432c-ba45-52888ead4f21

import Mathlib
import Definitions.hex_8a.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSHProps
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_6d.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSHProps
import Theorems.hex_18.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_norm_le_rho_a6575bed0833
import Theorems.hex_be.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_h_ec85c06c18ca
import Theorems.hex_db.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_isOpen_noZeroBlock_d982401b3f8e
import Theorems.hex_1a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_leviForm_phi_nonneg_f9953347f1be
import Theorems.hex_63.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_levi_Phi_d5cfcffc1145


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi (sqSum)
open GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi (levi_Phi leviForm_phi_nonneg isOpen_noZeroBlock blk)
open GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSHProps
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSHProps
theorem _root_.solution (P : Ideal (MRing ι)) : MonomialsBounded P (scaledFSH ι) (fun _ => 1) := by
  intro z _ μ hμ
  rw [scaledFSH_h, norm_prod, Fintype.prod_sigma]
  have hρ : ∀ k, 0 ≤ (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩) := fun k => norm_nonneg _
  have hblk : ∀ k, ∏ i, ‖z ⟨k, i⟩ ^ μ ⟨k, i⟩‖ ≤ (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩) := by
    intro k
    calc ∏ i, ‖z ⟨k, i⟩ ^ μ ⟨k, i⟩‖ ≤ ∏ i, (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩) ^ μ ⟨k, i⟩ := by
          refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_rho z k i) _
      _ = (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩) := by
          rw [Finset.prod_pow_eq_pow_sum, hμ k]
          exact pow_one _
  calc ∏ k, ∏ i, ‖z ⟨k, i⟩ ^ μ ⟨k, i⟩‖ ≤ ∏ k, (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩) :=
        Finset.prod_le_prod (fun k _ => Finset.prod_nonneg fun i _ => norm_nonneg _) fun k _ => hblk k
    _ ≤ (∏ k, (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩)) * Real.exp 1 :=
        le_mul_of_one_le_right (Finset.prod_nonneg fun k _ => hρ k) (Real.one_le_exp zero_le_one)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSHProps
