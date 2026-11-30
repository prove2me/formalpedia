-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_of_lemmaE_aa7591650471
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:50:47.50763+00:00
-- url     : https://prove2.me/submissions/48854ab6-8fe9-4546-b1c6-903f9c6bc489

import Mathlib
import Definitions.hex_d7.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Assembly
import Definitions.hex_2e.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListProductMass
import Definitions.hex_65.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLog
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Definitions.hex_da.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PProductBounds
import Definitions.hex_f2.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStep
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
import Definitions.hex_02.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Imports
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Definitions.hex_fc.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_OfListTailLog
import Theorems.hex_58.hex_21.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLog_of_lemmaE_4ec7075b114f
import Theorems.hex_32.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_of_listTailLog_800172a54d74


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace TailBound
theorem _root_.solution (hE : LemmaETailLog.Statement) (hM : ListMono.Statement)
    (hC : RegSection.Statement) (hS : TailShift.Statement) : TailBound.Statement :=
  TailBound.of_listTailLog (ListTailLog.of_lemmaE hE hM hC hS)
end TailBound
end GroundTheory.Heights₂.Heights.AnalyticLimit
