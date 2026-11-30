-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TheoremWSetting_inhabited_f265ab9451b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:52:40.221169+00:00
-- url     : https://prove2.me/submissions/e77e70e6-96b1-4534-9acd-bcffe3007257

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_60.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144
import Theorems.hex_5b.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_isRatWeight_zero_a5001f74db35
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
namespace TheoremWSetting
theorem _root_.solution : TheoremWSetting d1 (sampleSystem 2 (by norm_num)) 1 40 0 0 :=
  ⟨⟨1, by norm_num⟩, one_pos, le_rfl, zero_mem_KSet_rankTwo_any 1, isRatWeight_zero d1,
    by rw [sampleSystem_two_B1W]; norm_num⟩
end TheoremWSetting
end GroundTheory.Heights₂.Heights.TheoremB
