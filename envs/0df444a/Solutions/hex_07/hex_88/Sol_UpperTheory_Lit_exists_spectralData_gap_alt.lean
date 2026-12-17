-- Prove2me | solution 1 for UpperTheory.Lit.exists_spectralData_gap_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:51:34.750529+00:00
-- url     : https://prove2.me/submissions/1fef0e5d-ac37-469a-af72-7866f8d25596

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Mathlib
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalSetting
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_33.hex_32.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BesselSpectral
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ab.hex_7e.Thm_GlobalTheory_ClassParam_exists_setting
import Theorems.hex_45.hex_cf.Thm_GlobalTheory_FinitenessBundle_finX_of_decay
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_Phase_IsMu_ph
import Theorems.hex_b0.hex_0a.Thm_GlobalTheory_St_SpectralData_exists_setting
import Theorems.hex_bb.hex_80.Thm_GlobalTheory_St_colDictCore_holds
import Theorems.hex_37.hex_1d.Thm_GlobalTheory_columnLevel_stabTriv
import Theorems.hex_25.hex_ac.Thm_GlobalTheory_fullExists_of_locTied
import Theorems.hex_af.hex_eb.Thm_P2M_CompanionTheory_Lime_BM_wuDecayOfGap_holds__2564b89370d7
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.ColDict
open GlobalTheory.St.SpectralData
open UpperTheory UpperTheory.Lit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace UpperTheory.Lit
theorem _root_.solution : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.RowsDef.RowsFinDim → ∀ (D : D7) (F : ∀ u, Formalism.L2.Forms.Forms0 D u), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → Formalism.L2.SG.Pf.LocCP.LocTied D → ∃ (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) (Y : Formalism.L2.SG.Full.Full X) (hF : FinX Y) (tr : ∀ u, Transport X u (F u)), X.B.I = Formalism.L2.SG.InstExistsPf.instOf D ∧ (∀ x : X.B.I.E, HEq (X.ιE x) x) ∧ X.MeasTie hb ∧ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCharAF X.B.I.F ψ ∧ Formalism.L2.SG.LocVol.IsStdChar ψ ∧ Formalism.L2.SG.MassDataConc.MeasCompatψ X ψ ∧ (∀ w, Formalism.L2.SG.LocVol.LocCompatX X ψ w) ∧ Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧ ∀ u, LevelMatch X (tr u) Y.hK ∧ ColDictInto X (tr u) Y.hK ∧ ColDictBij X (tr u) Y.hK ∧ ColDictIsom X (tr u) Y.hK (Y.cs u) (hF.shInj u) := by
  intro hSW hRF D F hG hLT
  obtain ⟨X, hb, ψ, hI, hι, hM, hψ, hstd, hCm, hL, hT⟩ := exists_setting hSW D F hG
  obtain ⟨Y⟩ := GlobalTheory.fullExists_of_locTied D X hLT
  obtain ⟨hWD, hph⟩ := CompanionTheory.Lime.BM.wuDecayOfGap_holds' D hG X
  have hF : FinX Y := GlobalTheory.FinitenessBundle.finX_of_decay hRF D X Y hWD hph
  choose tr htr using hT Y.hK
  refine ⟨X, hb, ψ, Y, hF, tr, hI, hι, hM, hψ, hstd, hCm, hL, hph, fun u => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := GlobalTheory.St.colDictCore_holds D X u (F u) (tr u) Y.hK (htr u)
    (GlobalTheory.columnLevel_stabTriv D X Y.hK u)
  exact ⟨htr u, h1, h2, h3 _ (Y.cs u) (hF.shInj u) (Y.colReps u)⟩
end UpperTheory.Lit
