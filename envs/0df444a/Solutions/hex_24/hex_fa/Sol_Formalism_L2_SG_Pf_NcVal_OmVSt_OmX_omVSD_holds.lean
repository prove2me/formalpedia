-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.omVSD_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:02.583314+00:00
-- url     : https://prove2.me/submissions/e3e57865-fa51-4909-b5f7-1a4ade38bef7

import Mathlib
import Definitions.hex_a0.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BaseLatticeLeSecondIsotropic
import Definitions.hex_07.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVOfOpen
import Definitions.hex_21.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXOmVSt
import Definitions.hex_94.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVPrimOfDdX
import Theorems.hex_81.hex_49.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVSD_of
import Theorems.hex_c5.hex_0f.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omVSDBwd_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution : OmVSD X := omVSD_of X (omVSDBwd_holds X)
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
