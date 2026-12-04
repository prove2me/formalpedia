-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.modUnits_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:53.218477+00:00
-- url     : https://prove2.me/submissions/e4ccb354-7118-46e4-9f97-293e51b51355

import Definitions.hex_c7.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfModUnits
import Definitions.hex_49.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfShUnit
import Theorems.hex_29.hex_95.Thm_Formalism_L2_SG_Pf_PCount_isUnit_lead_monomial
import Theorems.hex_71.hex_09.Thm_Formalism_L2_SG_Pf_PCount_blkMod_isUnit
import Theorems.hex_0e.hex_33.Thm_Formalism_L2_SG_Pf_PCount_nSh_isUnit
import Theorems.hex_eb.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_sgF_sgF
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c6.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
import Theorems.hex_3b.hex_52.Thm_P2M_Formalism_L2_SG_Pf_AtPt_pTau_ne__80f0a71dd28b
import Theorems.hex_36.hex_92.Thm_P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43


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
theorem _root_.solution (hS : ShUnit D) : ModUnits Zd := by
  intro p T T' w hl
  refine ⟨?_, ?_, nSh_isUnit _ (hS p _)⟩
  · have h := isUnit_lead_monomial (sgF w) (sgF_sgF w) hl (fun a => pTau w.1 a.val)
      (fun a => isUnit_iff_ne_zero.2 (pTau_ne' w _)) (ptMat w) (ptMat_apply' w)
    exact h.ne_zero
  · exact isUnit_lead_monomial (sgF w) (sgF_sgF w) hl _
      (fun a => blkMod_isUnit Zd T T' p w a.castSucc (Fin.castSucc_ne_last a)) _ (modMat_apply' Zd.δ T T' p w)
end Formalism.L2.SG.Pf.PCount
