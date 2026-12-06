-- Prove2me | solution 2 for Formalism.L2.SG.Pf.PCount.partnerCount_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:29.268292+00:00
-- url     : https://prove2.me/submissions/4ef05767-643a-42fe-b459-5fffdb867f5f

import Definitions.hex_13.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIntegral
import Definitions.hex_42.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIso
import Theorems.hex_48.hex_92.Thm_Formalism_L2_SG_Pf_PCount_bridgeBA_of
import Theorems.hex_f3.hex_74.Thm_Formalism_L2_SG_Pf_PCount_partnerCount_of_integral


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
open Formalism.MainNotions.S Formalism.L2.SG.Pf.AtPt
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {D : Formalism.BasicNotions.D7} (Zd : Formalism.L2.SG.TermLoc.LocDat D) (hT2 : Formalism.MainNotions.ThinScalesBound.T2 D)
    (hI : IntGenP Zd) (hB : BridgeIso) : PartnerIsomorphismCount Zd :=
  partnerCount_of_integral Zd hT2 hI (bridgeBA_of hB)
end Formalism.L2.SG.Pf.PCount
