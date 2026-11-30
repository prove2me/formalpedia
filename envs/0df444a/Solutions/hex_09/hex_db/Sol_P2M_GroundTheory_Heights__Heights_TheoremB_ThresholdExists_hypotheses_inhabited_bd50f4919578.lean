-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_ThresholdExists_hypotheses_inhabited_bd50f4919578
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:20.486525+00:00
-- url     : https://prove2.me/submissions/716359a5-3876-46c2-92d9-a262ec328695

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_ea.hex_58.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_B1W_0eff2a255ffc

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
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace ThresholdExists
theorem _root_.solution :
    0 < d1.f ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (sampleSystem 2 (by norm_num)).thresholdB 1 ≤ 40 := by
  refine ⟨by norm_num, one_pos, le_rfl, ?_⟩
  rw [sampleSystem_two_B1W]
end ThresholdExists
end GroundTheory.Heights₂.Heights.TheoremB
