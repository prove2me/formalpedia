-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.NOf.nofib_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:31.974167+00:00
-- url     : https://prove2.me/submissions/c56955c6-4c9a-4dbb-8269-1b5cc685d88f

import Mathlib
import Definitions.hex_73.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ThetaIntMem
import Definitions.hex_1e.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAsm
import Definitions.hex_90.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibFibC
import Theorems.hex_29.hex_56.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_fibQ_holds
import Theorems.hex_e2.hex_76.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_nofib_of_fibQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution : Formalism.L2.SG.Pf.NcReal.JX.NOfib := nofib_of_fibQ fibQ_holds
end Formalism.L2.SG.Pf.NcReal.JX.NOf
