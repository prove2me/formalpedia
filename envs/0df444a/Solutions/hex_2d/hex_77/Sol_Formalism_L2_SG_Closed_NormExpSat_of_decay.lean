-- Prove2me | solution 1 for Formalism.L2.SG.Closed.NormExpSat_of_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:51:48.348259+00:00
-- url     : https://prove2.me/submissions/2591fe79-5b2c-402a-8127-be2c603a627b

import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Definitions.hex_55.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabFinal
import Definitions.hex_f6.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabMajPtPf
import Definitions.hex_71.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfFinal
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_a6.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullTied
import Definitions.hex_1c.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HostUnram
import Definitions.hex_0c.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocDualGen
import Definitions.hex_4c.hex_61.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocHaarRR
import Definitions.hex_62.hex_84.Def_Formalism_PeriodIntegrals_LocHaarRR
import Definitions.hex_3b.hex_9d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PinHostLoc
import Definitions.hex_e9.hex_90.Def_Formalism_PeriodIntegrals_PinHostLoc
import Definitions.hex_f9.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormExpSatHolds
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Theorems.hex_02.hex_b0.Thm_Formalism_L2_SG_Closed_FoldOKC_outright
import Theorems.hex_b1.hex_fb.Thm_Formalism_L2_SG_Closed_OOIntAllC_outright
import Theorems.hex_28.hex_9f.Thm_Formalism_L2_SG_Closed_FundExistsC_holds
import Theorems.hex_f3.hex_ec.Thm_Formalism_L2_SG_Closed_OOFundIndepC_holds
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_91.hex_dd.Thm_Formalism_L2_SG_Pf_positive_definite_isomorphism
import Theorems.hex_7c.hex_5d.Thm_P2M_Formalism_L2_SG_NormCut_normExpSatC__of_PD_78e0494d90b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf Formalism.L2.SG.TermOp.Vanish
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hWX : Formalism.L2.SG.WuDecay.WuDecay X)
    (Y : Full X) (u u' : D.what₂.Word)
    (hA : AmpWellDef (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u'))
    (hAbs : AbsConvT (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u')) :
    NormExpSat (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') := by
  have hF := FundExistsC_holds D X Y u u'
  have hO : ∀ w, Formalism.L2.SG.WuDecay.FoldOK X w Y.hK :=
    fun w => FoldOKC_outright D X Y w (level_subgroup_properties X) hWX
  have hI := OOIntAllC_outright D X Y u u' (hO u) (hO u') hF
  exact Formalism.L2.SG.NormCut.normExpSatC'_of_PD (fun D => Formalism.L2.SG.Pf.positive_definite_isomorphism D) D X Y u u' hI hA
    (OOFundIndepC_holds D X Y u u' hF hI) hAbs
end Formalism.L2.SG.Closed
