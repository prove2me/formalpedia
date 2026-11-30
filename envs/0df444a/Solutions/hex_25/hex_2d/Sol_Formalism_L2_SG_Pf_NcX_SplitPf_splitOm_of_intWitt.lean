-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.SplitPf.splitOm_of_intWitt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:02:12.367808+00:00
-- url     : https://prove2.me/submissions/2ee55ac9-d4b7-40fd-aac8-319fcb61bd63

import Mathlib
import Definitions.hex_72.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXBoxVolPf
import Definitions.hex_7f.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXOmDecomp
import Definitions.hex_00.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXAdTup
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXLocSB
import Definitions.hex_d1.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXWittLoc
import Definitions.hex_a5.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitPf
import Theorems.hex_27.hex_0e.Thm_Formalism_L2_SG_Pf_NcX_SplitPf_omega_splitting_of_witt
import Theorems.hex_7d.hex_ec.Thm_Formalism_L2_SG_Pf_NcX_WittLocPf_local_witt_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.SplitPf
open Formalism.L2.SG.Pf.NcX
namespace Formalism.L2.SG.Pf.NcX.SplitPf
theorem _root_.solution (hI : LocSBPf.IntWittAE) : Formalism.L2.SG.Pf.NcSplit.SplitOm :=
  omega_splitting_of_witt WittLocPf.local_witt_theorem hI
end Formalism.L2.SG.Pf.NcX.SplitPf
