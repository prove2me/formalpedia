-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpFinal.ampUnif_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:40:02.05148+00:00
-- url     : https://prove2.me/submissions/2196e222-eaea-46b3-bbb8-ab32ec73d72e

import Definitions.hex_0f.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpCell
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_6a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpFinal
import Theorems.hex_a5.hex_aa.Thm_Formalism_L2_S_Pv_AmpFinal_rootCmp_of_parts
import Theorems.hex_93.hex_23.Thm_P2M_Formalism_MainNotions_S_Pv_LemmaJ_ampUnif_of__63dfc32496ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpFinal
open Formalism.MainNotions.S.Pv.LemmaJ
namespace Formalism.L2.S.Pv.AmpFinal
theorem _root_.solution (hAO : AmpOrbU) (hRJ : RootJac) (hRH : RootHaar) (hOQ : OrbQuotEx) (hRA : RelAtPt)
    (hNZ : AmpNZ) : AmpUnif :=
  ampUnif_of' hAO (rootCmp_of_parts hRJ hRH hOQ hRA) hNZ
end Formalism.L2.S.Pv.AmpFinal
