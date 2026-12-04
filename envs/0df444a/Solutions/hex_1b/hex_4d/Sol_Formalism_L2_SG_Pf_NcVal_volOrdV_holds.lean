-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.volOrdV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:18.713579+00:00
-- url     : https://prove2.me/submissions/23925ff5-c5f8-4634-a416-997b9b7f1ae8

import Definitions.hex_06.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrd
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdFull
import Theorems.hex_d8.hex_2d.Thm_Formalism_L2_SG_Pf_NcVal_volOrdV_of
import Theorems.hex_bb.hex_90.Thm_Formalism_L2_SG_Pf_conductor_inverse_different


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
    (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) : VolOrdV X u u' ψ :=
  volOrdV_of X u u' ψ Formalism.L2.SG.Pf.conductor_inverse_different
end Formalism.L2.SG.Pf.NcVal
