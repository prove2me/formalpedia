-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.f_mem_MMg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:49.046651+00:00
-- url     : https://prove2.me/submissions/2928015b-6f64-468a-9dfc-7acce461b46b

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock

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
theorem _root_.solution (i : Fin (D.R.rS + 1)) : F0.fvec i ∈ MMg D F0 F' :=
  Submodule.subset_span (Or.inl ⟨i, rfl⟩)
end Formalism.L2.SG.Pf.Cnt.R3
