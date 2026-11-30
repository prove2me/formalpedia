-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_CorollaryBSecond_hypotheses_inhabited_479a8eeb80aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:38.687974+00:00
-- url     : https://prove2.me/submissions/28a0cf6f-02e0-4d76-8c5b-7db1f73f0291

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_c8.hex_48.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_rankTwo_D_8814f541f147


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
namespace CorollaryBSecond
theorem _root_.solution :
    (X p0 : LamPoly d1).IsHomogeneous d1.D ∧ (1 : LamPoly d1).IsHomogeneous (d1.D - 1) := by
  refine ⟨?_, ?_⟩
  · rw [rankTwo_D]; exact isHomogeneous_X ℝ p0
  · rw [rankTwo_D]; exact isHomogeneous_one _ _
end CorollaryBSecond
end GroundTheory.Heights₂.Heights.TheoremB
