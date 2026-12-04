-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.natsmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:05:58.253784+00:00
-- url     : https://prove2.me/submissions/7f79d1be-08da-4815-8cde-c789d7178245

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Theorems.hex_15.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_R3_smulO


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
theorem _root_.solution (n : ℕ) {N : Submodule (𝓞 D.host.E) (VS D).V} {x : (VS D).V} (hx : x ∈ N) :
    ((n : ℕ) : D.host.E) • x ∈ N := by
  have := N.smul_mem ((n : ℕ) : 𝓞 D.host.E) hx
  rwa [smulO, map_natCast] at this
end Formalism.L2.SG.Pf.Cnt.R3
