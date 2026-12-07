-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.finConv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:04.17801+00:00
-- url     : https://prove2.me/submissions/44073ec9-76be-4c94-9e99-16f820196731

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_28.hex_ad.Thm_PositivityTheory_Rg_BcB_F_FinConv_isTestFunction_mulConvolution
import Theorems.hex_82.hex_b0.Thm_PositivityTheory_Rg_BcB_F_FinConv_positionTest
import Theorems.hex_88.hex_c8.Thm_PositivityTheory_Rg_BcB_F_FinConv_isOpen_levelSub
import Theorems.hex_1b.hex_63.Thm_PositivityTheory_Rg_BcB_F_FinConv_vol_ne
import Theorems.hex_c6.hex_8e.Thm_PositivityTheory_Rg_BcB_F_FinConv_finFn_hcs
import Theorems.hex_66.hex_93.Thm_PositivityTheory_Rg_BcB_F_FinConv_finFn_inv
import Theorems.hex_00.hex_a6.Thm_PositivityTheory_Rg_BcB_F_FinConv_conv_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (h1 : IntHint) (h2 : HintProd) (h3 : Slots) : FinConv := by
  intro E _ _ _ B S hS
  obtain ⟨hmul, hcont, hinj, hsurj, hev, hK, hcpt⟩ := h3 E B.a B.b S hS
  refine ⟨FinConv.vol_ne B, fun φ₁ φ₂ h₁ h₂ => ⟨FinConv.finFn_hcs hev hcpt h₁ h₂, ?_, fun φ₁' φ₂' h₁' h₂' =>
    ⟨FinConv.isTestFunction_mulConvolution h₁ h₁', FinConv.isTestFunction_mulConvolution h₂ h₂', fun g =>
      FinConv.conv_eq h1 h2 B hmul hcont hinj hsurj hev hK hcpt h₁ h₂ h₁' h₂' g⟩⟩⟩
  obtain ⟨L, hL, hLe⟩ := FinConv.positionTest (S := S) h₁ h₂
  exact ⟨FinConv.levelSub hmul L,
    FinConv.isOpen_levelSub hmul hcont hK L (fun i => ⟨(hL i).1, (hL i).2.1⟩) (hLe.mono fun i hi => hi.1),
    FinConv.finFn_inv hmul hev L (fun i => (hL i).2.2) (hLe.mono fun i hi => hi.2)⟩
end PositivityTheory.Rg.BcB.F
