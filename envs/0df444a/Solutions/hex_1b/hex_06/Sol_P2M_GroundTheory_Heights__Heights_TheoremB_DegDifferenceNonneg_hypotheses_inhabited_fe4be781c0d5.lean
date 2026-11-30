-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_DegDifferenceNonneg_hypotheses_inhabited_fe4be781c0d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:41.883426+00:00
-- url     : https://prove2.me/submissions/2a25a062-681c-4197-b9cf-e791868c9f70

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume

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
namespace DegDifferenceNonneg
theorem _root_.solution :
    (0 : ℝ) ≤ 0 ∧ IsDominant d1 (0 : Weight d1) ∧
      IsDominant d1 ((sampleSystem 2 (by norm_num)).lamPP 0 0) := by
  refine ⟨le_rfl, fun _ _ _ _ => by simp, fun _ _ _ _ => ?_⟩
  simp [VolumeSystem.lamPP]
end DegDifferenceNonneg
end GroundTheory.Heights₂.Heights.TheoremB
