-- Prove2me | solution 1 for GlobalTheory.CarrierGap.theoremS_leaves_of_carrierG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:23:18.686521+00:00
-- url     : https://prove2.me/submissions/5bc5ad95-ecb8-4c83-a4aa-c4fece239fd0

import Mathlib
import Definitions.hex_81.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSConclusion
import Definitions.hex_7a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXVIndepP
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_8e.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsCC
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
import Definitions.hex_97.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsGV
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermRepUnram
import Definitions.hex_25.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFinDenseMain
import Definitions.hex_7d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhsWLimOfLeaves
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CarrierNeedsFromD
import Definitions.hex_52.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffK0Closed
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_CarrierGap_vIndepAtAllP_ofG
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_47.hex_79.Thm_Formalism_L2_SG_Closed_AbsConvC_outright
import Theorems.hex_76.hex_3a.Thm_Formalism_L2_SG_Closed_CovolRef_outright
import Theorems.hex_b7.hex_82.Thm_Formalism_L2_SG_Closed_CutLeavesDeep_outright
import Theorems.hex_02.hex_b0.Thm_Formalism_L2_SG_Closed_FoldOKC_outright
import Theorems.hex_a5.hex_75.Thm_Formalism_L2_SG_Closed_KppOffC_holds
import Theorems.hex_45.hex_52.Thm_Formalism_L2_SG_Closed_NormProd_holds
import Theorems.hex_b1.hex_fb.Thm_Formalism_L2_SG_Closed_OOIntAllC_outright
import Theorems.hex_78.hex_12.Thm_Formalism_L2_SG_Closed_volume_determined
import Theorems.hex_6a.hex_01.Thm_Formalism_L2_SG_DataCut_rowsInputP_of_normProd
import Theorems.hex_b3.hex_89.Thm_Formalism_L2_SG_Pf_CarrierXAll_kFinDense_holds
import Theorems.hex_bb.hex_0f.Thm_Formalism_L2_SG_Pf_CarrierXAll_kFinNZ_of
import Theorems.hex_8d.hex_7d.Thm_Formalism_L2_SG_Pf_Cnt_densInputT_holds
import Theorems.hex_fb.hex_83.Thm_Formalism_L2_SG_Pf_Cnt_formulaCT_holds
import Theorems.hex_8b.hex_14.Thm_Formalism_L2_SG_Pf_Coef_rowsDatumP_of_deep
import Theorems.hex_61.hex_02.Thm_Formalism_L2_SG_Pf_MassDataX_densNonnegAll_holds
import Theorems.hex_b1.hex_b4.Thm_Formalism_L2_SG_Pf_MassDataX_dvPosC_holds
import Theorems.hex_e8.hex_3f.Thm_Formalism_L2_SG_Pf_MassDataX_massDataVolAll_of
import Theorems.hex_d0.hex_c9.Thm_Formalism_L2_SG_Pf_MassDataX_typedAll_holds
import Theorems.hex_8c.hex_a4.Thm_Formalism_L2_SG_Pf_NcAllC_normalizing_constants_all
import Theorems.hex_f7.hex_8c.Thm_Formalism_L2_SG_Pf_ProdConvCut2_prodConvAll_holds
import Theorems.hex_b2.hex_75.Thm_Formalism_L2_SG_Pf_finXC_of
import Theorems.hex_b9.hex_b8.Thm_Formalism_L2_SG_Pf_localModelAt_holds
import Theorems.hex_cf.hex_56.Thm_Formalism_L2_SG_Pf_wuDecayOfGap_of_uniqGap
import Theorems.hex_75.hex_b4.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_choicesC_holds
import Theorems.hex_56.hex_d9.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_linkAll_holds
import Theorems.hex_c5.hex_2f.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_massDataInputsAll_of
import Theorems.hex_df.hex_f9.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_massDataPosAll_of
import Theorems.hex_34.hex_8d.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_rowFormAllP_of
import Theorems.hex_6c.hex_6c.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_rowsSum_of_formula_volume
import Theorems.hex_87.hex_c8.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_splitAll_holds
import Theorems.hex_6c.hex_43.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_realObj_inInfinityX_jsz
import Theorems.hex_54.hex_39.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_realObj_inInfinityX_jsz
import Theorems.hex_38.hex_9f.Thm_Formalism_L2_SG_TheoremSConclusion_kExpTiedS_holds
import Theorems.hex_1e.hex_16.Thm_Formalism_L2_SG_TheoremSConclusion_rowsInputP_of_dataCut
import Theorems.hex_ef.hex_1f.Thm_locFramePrim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TheoremSConclusion
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism.L2.SG.SpectralTiesReal Formalism.L2.SG.PoincareAmplitudeLowerBounds
open GlobalTheory GlobalTheory.CarrierGap
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] [Fact Formalism.L2.SG.Pf.CarrierXAll.KFinDense] [Fact PI.AprimeInfW.GaugeVolUD] [Fact Formalism.L2.SG.Pf.WB.RhsWLim] [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG] [Fact Formalism.L2.SG.Pf.CarrierT.CoefCapAll]
namespace GlobalTheory.CarrierGap
theorem _root_.solution
    (hCar : CarrierP)
    (hNG : Formalism.L2.SG.RowsPos.RowNGP)
    (hRFD : Formalism.L2.SG.RowsDef.RowsFinDim) (wMU : CompanionTheory.Lime.BM.UniqGap)
    (bSW : _root_.PI.VolStabS.MassDataS.SWXS) :
    TheoremSClosedHypotheses := by
  have hFC : FormulaC := Formalism.L2.SG.Pf.Cnt.formulaCT_holds
  have kD := Formalism.L2.SG.Pf.CarrierXAll.kFinDense_holds
  have rVA : VIndepAtAllP :=
    vIndepAtAllP_ofG wMU (Formalism.L2.SG.Pf.CarrierXAll.kFinNZ_of kD)
  have rVP : Formalism.L2.SG.VolPin.VolumeOddGeneric := Formalism.L2.SG.Closed.volume_determined
  have hWu : Formalism.L2.SG.Pf.WuDecayOfGap := Formalism.L2.SG.Pf.wuDecayOfGap_of_uniqGap wMU
  have hDI := Formalism.L2.SG.Pf.Cnt.densInputT_holds
  have hLM : ∀ D : D7, Formalism.L2.SG.DataInst.LocalModelAt D := Formalism.L2.SG.Pf.localModelAt_holds
  exact ⟨hLM, hDI, fun D => rowsInputP_of_dataCut (Formalism.L2.SG.DataCut.rowsInputP_of_normProd (Formalism.L2.SG.Closed.NormProd_holds D)
    (Formalism.L2.SG.Pf.Coef.rowsDatumP_of_deep (Formalism.L2.SG.Closed.CutLeavesDeep_outright D))),
    hNG,
    Formalism.L2.SG.Closed.KppOffC_holds, hCar, kExpTiedS_holds,
    Formalism.L2.SG.Closed.FoldOKC_outright, Formalism.L2.SG.Closed.OOIntAllC_outright, Formalism.L2.SG.Closed.AbsConvC_outright,
    Formalism.L2.SG.Pf.finXC_of hWu hRFD, hWu, choicesC_holds,
    hFC, rowsSum_of_formula_volume hFC rVP, rowFormAllP_of hFC rVP rVA (Formalism.L2.SG.Pf.NcAllC.normalizing_constants_all Formalism.L2.SG.Closed.CovolRef_outright bSW), massDataInputsAll_of
      (massDataPosAll_of Formalism.L2.SG.Pf.ProdConvCut2.prodConvAll_holds bSW (fun X v => Formalism.L2.SG.Pf.MassDataX.dvPosC_holds X v) Formalism.L2.SG.Pf.MassDataX.densNonnegAll_holds)
      (Formalism.L2.SG.Pf.MassDataX.massDataVolAll_of bSW) Formalism.L2.SG.Pf.ProdConvCut2.prodConvAll_holds Formalism.L2.SG.Pf.MassDataX.typedAll_holds
      (fun _ hg X u u' => Formalism.L2.SG.RealObj.EnergyConvJ.BM.realObj_inInfinityX_jsz wMU hg X u u' 1 one_pos) _root_.locFramePrim, linkAll_holds, splitAll_holds⟩
end GlobalTheory.CarrierGap
