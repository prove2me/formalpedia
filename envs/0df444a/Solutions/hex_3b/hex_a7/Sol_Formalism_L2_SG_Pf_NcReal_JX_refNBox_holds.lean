-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.refNBox_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:45:22.362799+00:00
-- url     : https://prove2.me/submissions/e6e48394-87de-4f3d-8492-9d01af1f4927

import Mathlib
import Definitions.hex_b7.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RefNBoxOf
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
import Definitions.hex_2f.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RefNBoxHolds
import Theorems.hex_19.hex_1e.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_frameRow_holds
import Theorems.hex_e7.hex_2f.Thm_Formalism_L2_SG_Pf_NcReal_JX_refNBox_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution : RefNBox := refNBox_of FR.frameRow_holds
end Formalism.L2.SG.Pf.NcReal.JX
