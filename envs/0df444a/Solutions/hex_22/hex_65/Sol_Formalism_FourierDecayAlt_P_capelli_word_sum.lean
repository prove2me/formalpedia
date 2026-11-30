-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.capelli_word_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T05:28:45.835112+00:00
-- url     : https://prove2.me/submissions/189723be-1ea0-4e92-b793-3cfc01c7bf08

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Theorems.hex_84.hex_7c.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_cvWordSumG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.JF.CVWordSum :=
  fun k r Y => Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.cvWordSumG k r Y
end Formalism.FourierDecayAlt.P
