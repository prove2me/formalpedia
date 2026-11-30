-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.split_bound_eleven_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:47:17.885131+00:00
-- url     : https://prove2.me/submissions/9b1f1f42-8f5d-4334-b5b6-4287c783890e

import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Theorems.hex_af.hex_fc.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_corollary_split_eleven_one
import Theorems.hex_56.hex_20.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_thmA_of
import Theorems.hex_f6.hex_cc.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_thmOne_of
import Theorems.hex_71.hex_d9.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_kernel_from_twist_holds
import Theorems.hex_fa.hex_81.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_kernel_twist_one_letter_holds
import Theorems.hex_1b.hex_e1.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieB
import Theorems.hex_2b.hex_93.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieFrame
import Theorems.hex_37.hex_07.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieFrameOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution : product_zeroth_first_parts.SplitConstantsUniformBound 11 1 := by
  unfold product_zeroth_first_parts.SplitConstantsUniformBound
  exact ⟨fun L hL => ⟨thmA_of tieB kernel_from_twist_holds tieFrame L hL, corollary_split_eleven_one tieB kernel_from_twist_holds tieFrame L hL⟩,
    fun L hL => thmOne_of tieB kernel_twist_one_letter_holds tieFrameOne L hL⟩
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
