-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.thmAGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:39:51.286041+00:00
-- url     : https://prove2.me/submissions/d8eba5a3-120c-4950-a7e5-9a3752ac116b

import Definitions.hex_24.hex_72.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAGaussOf
import Definitions.hex_90.hex_a1.Def_Formalism_GaussJetBounds_GaussJetProofs_Transfer
import Definitions.hex_7d.hex_f4.Def_Formalism_GaussJetBounds_GaussJetProofs_FJEval
import Definitions.hex_19.hex_b5.Def_Formalism_GaussJetBounds_GaussJetProofs_Labels
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Theorems.hex_71.hex_1e.Thm_Formalism_DworkPowerSeriesWeights_admissibleTransfer
import Theorems.hex_2a.hex_b5.Thm_Formalism_DworkPowerSeriesWeights_frame_jet_evaluation
import Theorems.hex_55.hex_c1.Thm_Formalism_DworkPowerSeriesWeights_gauss_sum_powers
import Theorems.hex_03.hex_3a.Thm_Formalism_DworkPowerSeriesWeights_labelsExist_statement
import Theorems.hex_a2.hex_94.Thm_Formalism_DworkPowerSeriesWeights_thmAGauss_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.DworkPowerSeriesWeights
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution : ThmAGauss :=
  thmAGauss_of admissibleTransfer frame_jet_evaluation labelsExist_statement gauss_sum_powers
end Formalism.DworkPowerSeriesWeights
