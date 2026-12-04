-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:11:58.855339+00:00
-- url     : https://prove2.me/submissions/7838c7b6-ffac-4404-8c17-9daf008080a7

import Mathlib
import Definitions.hex_f3.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLast
import Definitions.hex_c8.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NormUnits
import Definitions.hex_6a.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsHolds
import Theorems.hex_f3.hex_d1.Thm_Formalism_L2_SG_Pf_Cnt_glueExists_of_last
import Theorems.hex_fe.hex_4c.Thm_Formalism_L2_SG_Pf_Cnt_last_unit_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : GlueExists :=
  glueExists_of_last last_unit_holds
end Formalism.L2.SG.Pf.Cnt
