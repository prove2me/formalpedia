-- Prove2me | solution 1 for GlobalTheory.GlueDat.orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:50.300092+00:00
-- url     : https://prove2.me/submissions/1f29e760-239c-4f63-a85a-8527073d5869

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_15.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedUnimodularLatticeIffLocalCompletionsStatement
import Definitions.hex_f7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericLocalTermsSelfDualLatticesStatement
import Definitions.hex_1d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianOrbitUniqueLatticeIntegralFramesStatement
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesHermitianTermsStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_ae.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalingsStatement
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOntoStatement
import Definitions.hex_eb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLatticeStatement
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_5b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentChangedRationalFramesOfUnitrianStatement
import Definitions.hex_58.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedLatticesLocalDataUnimodular
import Theorems.hex_ff.hex_b0.Thm_GlobalTheory_T_frameDual_unipotentGroup_acts_unitriangular_onto
import Theorems.hex_29.hex_96.Thm_GlobalTheory_T_rational_unitriangular_frame_change_local_scalings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlueDat
variable {D : D7}
namespace GlobalTheory.GlueDat
theorem _root_.solution (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) {Tn T'n : ℕ}
    (F G : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' G' : LFlag (VS D) D.R.rS (T'n : D.host.E))
    (hB : Based Z FP Tn T'n F F') (hR : ∀ p, (FP p).RelG (LocNG.theta (Z.M p)))
    (hG : Tri D.host.E (frame F) (frame G)) (hG' : Tri D.host.E (frame F') (frame G')) (p : PlF D) :
    (∃ n ∈ (FP p).A.N, scaled Z p (frame G) = fun b => n ((FP p).A.f b)) ∧
    (∃ n ∈ (FP p).B.N, scaled Z p (frame G') = fun b => n ((FP p).B.f b)) := by
  obtain ⟨A, hA, hAc⟩ := hG
  obtain ⟨A', hA', hAc'⟩ := hG'
  obtain ⟨Ap, hAp, -⟩ := GlobalTheory.T.rational_unitriangular_frame_change_local_scalings D Z _ _ A hA hAc
  obtain ⟨Ap', hAp', -⟩ := GlobalTheory.T.rational_unitriangular_frame_change_local_scalings D Z _ _ A' hA' hAc'
  have hN := (hR p).2.2.2.2.2.2
  have hfA : (FP p).A.f = scaled Z p (frame F) := (hB p).1
  have hfB : (FP p).B.f = scaled Z p (frame F') := (hB p).2.1
  refine ⟨?_, ?_⟩
  · exact (GlobalTheory.T.frameDual_unipotentGroup_acts_unitriangular_onto (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS (FP p).A hN.2.1).2.2 (scaled Z p (frame G))
      (by rw [hfA]; exact ⟨Ap p, (hAp p).1, (hAp p).2⟩)
  · exact (GlobalTheory.T.frameDual_unipotentGroup_acts_unitriangular_onto (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS (FP p).B hN.2.2.2.1).2.2 (scaled Z p (frame G'))
      (by rw [hfB]; exact ⟨Ap' p, (hAp' p).1, (hAp' p).2⟩)
end GlobalTheory.GlueDat
