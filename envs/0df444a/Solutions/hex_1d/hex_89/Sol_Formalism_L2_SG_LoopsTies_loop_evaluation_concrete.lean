-- Prove2me | solution 1 for Formalism.L2.SG.LoopsTies.loop_evaluation_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:45:44.680741+00:00
-- url     : https://prove2.me/submissions/f2371ae4-332f-4696-9d77-e81e17086b80

import Mathlib
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Definitions.hex_53.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpFibreConstHolds
import Definitions.hex_cd.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GammaFixedOfHypotheses
import Definitions.hex_ff.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCountHolds
import Definitions.hex_5f.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittExistsHolds
import Definitions.hex_70.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairAmpConstWd
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Theorems.hex_38.hex_24.Thm_Formalism_L2_SG_LoopsTies_loop_evaluation_threshold_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_96.hex_3d.Thm_Formalism_FourierDecayAlt_P_loop_kernels
import Theorems.hex_db.hex_34.Thm_Formalism_FourierDecayAlt_P_subfamilyAlt
import Theorems.hex_4b.hex_39.Thm_Formalism_HermitianLattices_Ext_L3_siegelMassRatio
import Theorems.hex_60.hex_01.Thm_Formalism_L2_SG_LoopsFinal_family_admitted_of_parts
import Theorems.hex_94.hex_b4.Thm_Formalism_L2_SG_LoopsFinal_termInjF
import Theorems.hex_74.hex_cb.Thm_Formalism_L2_SG_LoopsTies_entryLatC_holds
import Theorems.hex_89.hex_18.Thm_Formalism_L2_SG_LoopsTies_gramDeterminant_of_unipotent_det
import Theorems.hex_7a.hex_62.Thm_Formalism_L2_SG_LoopsTies_normTieC_holds
import Theorems.hex_83.hex_22.Thm_Formalism_MainNotions_BridgeLemma_formAt_family
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_11.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46
import Theorems.hex_c4.hex_fe.Thm_beta_l_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsCut
  Formalism.L2.SG.LoopsFinal Formalism.L2.SG.LoopsEv Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ)
  (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, HidaSetting (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Full (X x hx i))
  (hF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), FinX (Y x hx i))
  (hI : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SIso (Fm.D x i).s (sOf (hF x hx i)))
  (hCT : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcTie (X x hx i) (Y x hx i))
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.LoopsTies
theorem _root_.solution (hFC : FrameChangeC) (hDU : DetUUC)
    (B : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), LoopLocDat (Fm.D x i) (Fm.L x i) u u' C1)
    (M : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
      LoopTermDat (Fm.D x i) (Fm.L x i) (termRelationsOfFamily Fm X Y hF hI hCT x hx i) u u' C1 (B x hx i u u'))
    (hRk : ∀ Cg cb Cu cT CT C0 : ℝ, PX.RanksF Fm C0 Cg cb Cu cT CT) (hL3 : VanishingOnXAndXPlusMass.Conclusion3Family Fm)
    (hAdm : AdmRec Fm C1)
    (hVol : ∀ Cg cb Cu cT CT C0 Aa : ℝ, VanishingOnXAndXPlus.FamilyTermVolumeSmallCellBound Fm C1 (termRelationsOfFamily Fm X Y hF hI hCT)
      (YtF Fm C1 X Y hF hI (W5 Fm X) (H5 Fm X Y hF hI) (A5 Fm X Y hF hI hCT) (hV5 Fm X Y hF hI hCT)
        (hFCOf Fm X Y hF hI (W5 Fm X) hFC) B M) Cg cb Cu cT CT C0 Aa)
    (hAmp : BridgeLemma₂.FamilyAmplitudeBounds Fm C1) :
    RowLoopsEv0 Fm (termRelationsOfFamily Fm X Y hF hI hCT) (termRelationsBaseData Fm X Y hF hI hCT) := by
  intro Cg cb Cw cT CT C0 A
  have hR := BridgeLemma₂.family_gluing_bounds_of_beta Fm C1 (termRelationsOfFamily Fm X Y hF hI hCT)
    (YtF Fm C1 X Y hF hI (W5 Fm X) (H5 Fm X Y hF hI) (A5 Fm X Y hF hI hCT) (hV5 Fm X Y hF hI hCT)
      (hFCOf Fm X Y hF hI (W5 Fm X) hFC) B M) (family_admitted_of_parts Fm C1 _ _ hAdm hVol) hAmp
    (fun x hx i u u' => ⟨normTieC_holds (Fm.D x i) (X x hx i) (Y x hx i) (hF x hx i) (hI x hx i) (W5 Fm X x hx i) (H5 Fm X Y hF hI x hx i) (A5 Fm X Y hF hI hCT x hx i) (hV5 Fm X Y hF hI hCT x hx i) u u',
      gramDeterminant_of_unipotent_det hDU (Fm.D x i) (X x hx i) (Y x hx i) (hF x hx i) (hI x hx i) (W5 Fm X x hx i) (H5 Fm X Y hF hI x hx i) (A5 Fm X Y hF hI hCT x hx i) (hV5 Fm X Y hF hI hCT x hx i) u u',
      entryLatC_holds (Fm.D x i) (X x hx i) (Y x hx i) (hF x hx i) (hI x hx i) (W5 Fm X x hx i) (H5 Fm X Y hF hI x hx i) (A5 Fm X Y hF hI hCT x hx i) (hV5 Fm X Y hF hI hCT x hx i) u u',
      termInjF Fm C1 X Y hF hI (W5 Fm X) (H5 Fm X Y hF hI) (A5 Fm X Y hF hI hCT) (hV5 Fm X Y hF hI hCT)
        (hFCOf Fm X Y hF hI (W5 Fm X) hFC) B M x hx i u u'⟩)
    (fun x i => beta_l_unique (Fm.D x i))
  obtain ⟨C₀, HR⟩ := hR Cg cb Cw cT CT C0 A
  obtain ⟨C'₀, Cl₀, H⟩ := loop_evaluation_threshold_zero Formalism.FourierDecayAlt.P.loop_kernels Formalism.FourierDecayAlt.P.subfamilyAlt
    Formalism.HermitianLattices.Ext.L3.siegelMassRatio Cg cb Cw cT CT C0 A C₀
  exact ⟨C'₀, Cl₀, H Fm C1 _ _ (termRelationsBaseData Fm X Y hF hI hCT) HR
    (Formalism.MainNotions.BridgeLemma.formAt_family Fm Cg cb Cw cT CT C0 (hRk Cg cb Cw cT CT C0) hL3
      (hAdm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Cg cb Cw cT CT C0 0).2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
end Formalism.L2.SG.LoopsTies
