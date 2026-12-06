-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ.omV_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:39.453457+00:00
-- url     : https://prove2.me/submissions/d21c8e94-6952-44a6-a39e-f8575b45811b

import Mathlib
import Definitions.hex_a9.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVMemEFHolds
import Definitions.hex_8a.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHoldsX
import Definitions.hex_16.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFfX
import Definitions.hex_59.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FFInertBHolds
import Definitions.hex_4c.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_LocalOmegaVolumeUnique
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_OmegaUnramifiedHolds
import Definitions.hex_1a.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTHoldsX
import Theorems.hex_42.hex_c7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVZ_omVLocU_holds
import Theorems.hex_c9.hex_a8.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVc_omVScale_holds
import Theorems.hex_f0.hex_48.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVGram_holds
import Theorems.hex_46.hex_d7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVLat_holds
import Theorems.hex_f2.hex_08.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVStd_holds
import Theorems.hex_5b.hex_b7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_omV_of_rest
import Theorems.hex_06.hex_d4.Thm_PI_OmVe_Top_fFInertB_holds
import Theorems.hex_dc.hex_5c.Thm_PI_OmVe_Top_fFSplitB_holds
import Theorems.hex_6d.hex_48.Thm_PI_OmVf_omVBadT_of_rest
import Theorems.hex_f8.hex_4c.Thm_PI_OmVg_redP_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PI.OmVg
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain PI.OmLocU PI.OmVd Formalism.L2.SG.Pf.NcVal.OmVSt
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
theorem omVBadT_of_ff (hStd : OmVStd X ψ) (hLat : OmVLat X) (hGram : OmVGram X u')
    (hFI : FFInertB) (hFS : FFSplitB) : OmVBadT X u' ψ :=
  PI.OmVf.omVBadT_of_rest X u' ψ hStd hLat hGram (redP_holds X u' ψ) hFI hFS
end PI.OmVg
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
theorem omVBadT_holds : OmVBadT X u' ψ :=
  PI.OmVg.omVBadT_of_ff X u' ψ (OmW.omVStd_holds X ψ) (OmW.omVLat_holds X) (OmW.omVGram_holds X u')
    PI.OmVe.Top.fFInertB_holds PI.OmVe.Top.fFSplitB_holds
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmVZ
end
end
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
theorem solution : Formalism.L2.SG.Pf.NcVal.OmV X u' ψ := by
  exact OmX.omV_of_rest X u' ψ (OmVc.omVScale_holds X u' ψ) (omVBadT_holds X u' ψ) (omVLocU_holds X ψ)
