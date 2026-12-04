-- Prove2me | solution 1 for GlobalTheory.StepTwo.Dyadic.bound_mod_two_of_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:50.316827+00:00
-- url     : https://prove2.me/submissions/e3d039d5-ca13-483c-9a78-8ef1048b2792

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_1f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddValLeOfNotMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
import Definitions.hex_b1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntiOfKer
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDualStatement
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalf
import Definitions.hex_0e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerDeterminantOrderBound
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerPresentationMatrixOfGaloisCohomology
import Definitions.hex_49.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastEqOneOfMod
import Definitions.hex_dc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundModTwoUniformizerAtTwoOfChebotarev
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_6a.hex_e9.Thm_GlobalTheory_ChooseForms_chooseH
import Theorems.hex_ed.hex_2b.Thm_GlobalTheory_ChosenPrimes_stepAB
import Theorems.hex_70.hex_cc.Thm_GlobalTheory_Growth_grow
import Theorems.hex_cd.hex_d1.Thm_GlobalTheory_NewPrime_step
import Theorems.hex_eb.hex_ca.Thm_GlobalTheory_NewRecip_reciprocity
import Theorems.hex_be.hex_f4.Thm_GlobalTheory_ResOrder_resBound
import Theorems.hex_7c.hex_74.Thm_GlobalTheory_ResRecip_reciprocity
import Theorems.hex_00.hex_17.Thm_GlobalTheory_ResSel_AltSpan_spanTwo_of_galHyp
import Theorems.hex_f6.hex_ce.Thm_GlobalTheory_ResSel_FirstPlace_firstHalf
import Theorems.hex_ca.hex_3e.Thm_GlobalTheory_ResSel_SpanOddPf_spanOdd
import Theorems.hex_90.hex_83.Thm_GlobalTheory_ScalarFrob_firstHalf
import Theorems.hex_0d.hex_9d.Thm_GlobalTheory_ScalarFrob_firstPlace
import Theorems.hex_8f.hex_ec.Thm_GlobalTheory_SelFun_oneMatrix_of_galoisCohomology
import Theorems.hex_e9.hex_9e.Thm_GlobalTheory_StageFirst_firstHalf
import Theorems.hex_e9.hex_f1.Thm_GlobalTheory_StepTwo_StartInd_start_of_resBound
import Theorems.hex_ba.hex_19.Thm_GlobalTheory_StepTwo_TwoBound_thmC_of_parts
import Theorems.hex_09.hex_87.Thm_GlobalTheory_T_residual_selmer_finrank_eq_dual
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_TateTop_Gen_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.Dyadic
namespace GlobalTheory.StepTwo.Dyadic
theorem _root_.solution : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), ThmC bkP := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 D N X bkP
  have hS := GlobalTheory.SelFun.oneMatrix_of_galoisCohomology h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 D N X bkP
  have hgw := GlobalTheory.T.residual_selmer_finrank_eq_dual h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 D N X bkP
  have hk4 := GlobalTheory.ScalarFrob.firstHalf h5 h6 h7 h4 D N X bkP
  refine GlobalTheory.StepTwo.TwoBound.thmC_of_parts D N X bkP (GlobalTheory.ChosenPrimes.stepAB h1 D N X) (fun i => GlobalTheory.ChooseForms.chooseH h8 D N X bkP i fun s hs =>
    ⟨GlobalTheory.ResSel.SpanOddPf.spanOdd D N X bkP i s hs, GlobalTheory.ResSel.AltSpan.spanTwo_of_galHyp D N X bkP i s hs, hgw i s hs⟩) fun i s hs => ⟨?_, ?_, ?_⟩
  · exact GlobalTheory.StepTwo.StartInd.start_of_resBound D N X bkP i s hs (GlobalTheory.ScalarFrob.firstPlace h5 h6 h7 D N X bkP i s hs) (GlobalTheory.ResOrder.resBound h4 D N X bkP i s hs (hk4 i s hs)
      (GlobalTheory.ResRecip.reciprocity h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 D N X bkP i s hs (hk4 i s hs)) (hgw i s hs))
  · exact GlobalTheory.Growth.grow h4 D N X bkP hS i s hs
  · exact GlobalTheory.NewPrime.step h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 D N X bkP hS i s hs
end GlobalTheory.StepTwo.Dyadic
