-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_MMg_8cb73765513e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:04.610476+00:00
-- url     : https://prove2.me/submissions/3cf2311d-0f2d-414e-b05e-4542ae31dc0d

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_2f.hex_6a.Thm_Formalism_L2_SG_Pf_Cnt_R3_natsmul_mem
import Theorems.hex_4e.hex_99.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__eq_6d2576b2a76c
import Theorems.hex_2a.hex_bb.Thm_Formalism_L2_SG_Pf_Cnt_R3_f_mem_MMg
import Theorems.hex_1e.hex_ca.Thm_Formalism_L2_SG_Pf_Cnt_R3_m_mem_MMg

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
theorem _root_.solution (b : Fin (D.R.rS + 1)) : F'.fl.fvec b ∈ MMg D F0 F' := by
  rw [f'_eq D F0 F' b]
  exact Submodule.add_mem _ (f_mem_MMg D F0 F' b) (natsmul_mem D _ (m_mem_MMg D F0 F' b))
end Formalism.L2.SG.Pf.Cnt.R3
