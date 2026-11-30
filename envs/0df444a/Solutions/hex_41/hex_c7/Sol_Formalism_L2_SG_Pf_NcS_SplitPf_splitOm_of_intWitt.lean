-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.SplitPf.splitOm_of_intWitt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:03:33.182719+00:00
-- url     : https://prove2.me/submissions/21bc8160-88b0-4d2e-ade3-6a781d49f5d9

import Mathlib
import Definitions.hex_35.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSBoxVolPf
import Definitions.hex_72.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSOmDecomp
import Definitions.hex_98.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSAdTup
import Definitions.hex_b7.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSKfOrb
import Definitions.hex_ae.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSLocSB
import Definitions.hex_9f.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSWittLoc
import Definitions.hex_02.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitPf
import Theorems.hex_56.hex_af.Thm_Formalism_L2_SG_Pf_NcS_SplitPf_omega_splitting_of_witt
import Theorems.hex_e6.hex_79.Thm_Formalism_L2_SG_Pf_NcS_WittLocPf_local_witt_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.SplitPf
open Formalism.L2.SG.Pf.NcS
namespace Formalism.L2.SG.Pf.NcS.SplitPf
theorem _root_.solution (hI : LocSBPf.IntWittAE) : Formalism.L2.SG.Pf.NcSplitS.SplitOm := by

  exact omega_splitting_of_witt WittLocPf.local_witt_theorem hI
end Formalism.L2.SG.Pf.NcS.SplitPf
