-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.partnerCount_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:01:19.980944+00:00
-- url     : https://prove2.me/submissions/e6ef4a99-d2f3-425f-9703-79f007c96676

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
theorem solution {D : Formalism.BasicNotions.D7} (Zd : Formalism.L2.SG.TermLoc.LocDat D) (hT2 : Formalism.MainNotions.ThinScalesBound.T2 D)
    (hI : IntGenP Zd) (hB : BridgeIso) : PartnerIsomorphismCount Zd := by
  exact partnerCount_of_integral Zd hT2 hI (bridgeBA_of hB)
