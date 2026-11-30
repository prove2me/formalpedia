-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_CorollaryBPrimeMonomial_hypotheses_inhabited_0d33d02b79b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:37.744795+00:00
-- url     : https://prove2.me/submissions/f455e292-938c-4a36-8c75-4e014e000950

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_f3.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_sum_a5fe0c99cdcf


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
namespace CorollaryBPrimeMonomial
theorem _root_.solution :
    ((Finsupp.single p0 2 : Idx d1 →₀ ℕ).sum fun _ e => e) = d1.D + 1 := by
  rw [Finsupp.sum_single_index rfl]
  rfl
end CorollaryBPrimeMonomial
end GroundTheory.Heights₂.Heights.TheoremB
