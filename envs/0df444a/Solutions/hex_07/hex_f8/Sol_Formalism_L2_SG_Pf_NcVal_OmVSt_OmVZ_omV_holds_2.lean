-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ.omV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:42:17.567729+00:00
-- url     : https://prove2.me/submissions/0f81654c-fd09-4e8d-bc8d-4411b7a10d11

import Mathlib
import Definitions.hex_a9.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVMemEFHolds
import Definitions.hex_8a.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHoldsX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Definitions.hex_4c.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LocalOmegaVolumeUnique
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OmegaUnramifiedHolds
import Definitions.hex_1a.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTHoldsX
import Theorems.hex_42.hex_c7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVZ_omVLocU_holds
import Theorems.hex_c7.hex_39.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVZ_omVBadT_holds
import Theorems.hex_c9.hex_a8.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVc_omVScale_holds
import Theorems.hex_5b.hex_b7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omV_of_rest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
theorem _root_.solution : Formalism.L2.SG.Pf.NcVal.OmV X u' ψ :=
  OmX.omV_of_rest X u' ψ (OmVc.omVScale_holds X u' ψ) (omVBadT_holds X u' ψ) (omVLocU_holds X ψ)
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
