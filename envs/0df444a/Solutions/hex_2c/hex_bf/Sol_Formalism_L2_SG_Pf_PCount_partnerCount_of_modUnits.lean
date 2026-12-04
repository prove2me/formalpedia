-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.partnerCount_of_modUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:59.922857+00:00
-- url     : https://prove2.me/submissions/70a64888-0c82-43a8-ad49-1d7682feec64

import Definitions.hex_ae.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadMAddCorner
import Definitions.hex_c7.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfModUnits
import Theorems.hex_77.hex_de.Thm_Formalism_L2_SG_Pf_PCount_modKind_of
import Theorems.hex_71.hex_8c.Thm_Formalism_L2_SG_Pf_PCount_leadZZ_holds
import Theorems.hex_da.hex_97.Thm_Formalism_L2_SG_Pf_PCount_partnerIsomorphismCount_of_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
variable {D : Formalism.BasicNotions.D7}
variable (Zd : LocDat D)
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (hT2 : Formalism.MainNotions.ThinScalesBound.T2 D) (hI : IntGenP Zd) (hU : ModUnits Zd) (hB : BridgeBA) : PartnerIsomorphismCount Zd :=
  partnerIsomorphismCount_of_bounds Zd hT2 hI (leadZZ_holds Zd) (modKind_of Zd hU) hB
end Formalism.L2.SG.Pf.PCount
