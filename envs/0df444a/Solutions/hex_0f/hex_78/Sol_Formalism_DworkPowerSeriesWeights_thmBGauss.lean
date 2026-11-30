-- Prove2me | solution 1 for Formalism.DworkPowerSeriesWeights.thmBGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T01:17:38.24393+00:00
-- url     : https://prove2.me/submissions/2645834b-f521-4445-97b2-5107806bb17c

import Definitions.hex_6d.hex_fb.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffQuadSer
import Definitions.hex_33.hex_4a.Def_Formalism_GaussJetBounds_GaussJetProofs_MfactEqProdUniv
import Definitions.hex_9c.hex_e1.Def_Formalism_GaussJetBounds_GaussJetProofs_OneRow
import Definitions.hex_79.hex_be.Def_Formalism_GaussJetBounds_GaussJetProofs_FirstRowMinorDegreeLeOne
import Definitions.hex_7b.hex_b3.Def_Formalism_GaussJetBounds_GaussJetProofs_IntegralOperatorsOnJets
import Definitions.hex_68.hex_e7.Def_Formalism_GaussJetBounds_GaussJetProofs_GaussB
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Theorems.hex_9b.hex_13.Thm_Formalism_DworkPowerSeriesWeights_theorem_B_gauss_sums


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.DworkPowerSeriesWeights
namespace Formalism.DworkPowerSeriesWeights
theorem _root_.solution : ThmBGauss := theorem_B_gauss_sums
end Formalism.DworkPowerSeriesWeights
