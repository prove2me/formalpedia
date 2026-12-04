-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_Cnt_R3_z__mem_MMg_3057dd389ce8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:28:59.752573+00:00
-- url     : https://prove2.me/submissions/ecabd498-f81a-4589-b799-321cd06cd391

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_0c.hex_49.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_MMg_8cb73765513e
import Theorems.hex_f2.hex_87.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution : F'.fl.z ∈ MMg D F0 F' := by
  rw [← fvec_last]; exact f'_mem_MMg D F0 F' _
end Formalism.L2.SG.Pf.Cnt.R3
