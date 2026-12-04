-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.omVDdLoc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:45:40.560836+00:00
-- url     : https://prove2.me/submissions/f6b0e681-8830-4c7f-8724-0e55e09a9c8a

import Mathlib
import Definitions.hex_97.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVPrimOfTrX
import Definitions.hex_a9.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVMemEFHolds
import Theorems.hex_64.hex_c5.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omVDdTr_holds
import Theorems.hex_65.hex_96.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omVDdLoc_of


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
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution : OmVDdLoc X := omVDdLoc_of X (omVDdTr_holds X)
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
