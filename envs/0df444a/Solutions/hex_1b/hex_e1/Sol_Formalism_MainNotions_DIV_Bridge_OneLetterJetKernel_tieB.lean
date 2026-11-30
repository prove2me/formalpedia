-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.tieB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:37:27.858801+00:00
-- url     : https://prove2.me/submissions/be22e772-ca70-4be8-9116-6db0940adec5

import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Theorems.hex_48.hex_91.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_tieB_of
import Theorems.hex_74.hex_9b.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_integrality_of_letter_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution : TieB := tieB_of integrality_of_letter_log
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
