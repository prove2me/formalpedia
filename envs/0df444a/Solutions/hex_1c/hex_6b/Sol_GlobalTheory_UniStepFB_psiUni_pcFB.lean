-- Prove2me | solution 1 for GlobalTheory.UniStepFB.psiUni_pcFB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:00:51.836004+00:00
-- url     : https://prove2.me/submissions/ca14260d-05f0-496b-95c2-f2ea5cce35d0

import Mathlib
import Definitions.hex_ae.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulMemIdVOfLines
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_13.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlaceStatement
import Definitions.hex_9c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrimAtOfMonoId
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_3c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulFractionalIdealCompletionSubsetIffMemQuotientStatement
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdVLeOfLoc
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardFramesSuccessiveLevelsStatement
import Definitions.hex_13.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralAdeleSmulDepthLatticeGridRowMemLatOStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledLatticeCompletionSupportedInvIdealSmulStatement
import Definitions.hex_b7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeRowMulVecMemModulusScaledCompletionStatement
import Definitions.hex_49.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdealMembershipOffModulusStatement
import Definitions.hex_d2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterTrivialFourierJacobiStep
import Theorems.hex_58.hex_2e.Thm_GlobalTheory_UniStepFB_unipotent_character_trivial_at_S0
import Theorems.hex_4d.hex_f2.Thm_GlobalTheory_UniStepFB_unipotent_character_trivial_off_S0
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_84.hex_e0.Thm_GlobalTheory_FinPl_FlatUnitPf_psiE_add
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_FinPl_PsiUnit_psiE_eq_one_of_local
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_ac.hex_de.Thm_GlobalTheory_MixPer_psiE_add
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_48.hex_74.Thm_GlobalTheory_SeeSaw_DiffDual_psiE_add
import Theorems.hex_65.hex_fd.Thm_GlobalTheory_SeeSaw_DiffDual_psiE_zero
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.UniStepFB
open GlobalTheory.FinPl GlobalTheory.FinPlLoc
namespace GlobalTheory.UniStepFB
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} W F => ∀ σ (h : 2 * (σ + 1) + 2 ≤ D.R.m) (h' : 2 * σ + 2 ≤ D.R.m),
    ∀ u : UX D (σ + 1), MxAt (fun _ => True) (u.1.1 - 1) → xFB F σ h' ⬝ u.1.1 - xFB F σ h' ∈ (pcFB W F σ h h').A₁ →
      psiUni W.ψ u.1 = 1 := by
  intro D hq T L μ0 hL sc G W M hM F hF σ h h' u hu hA
  have key : ∀ i j : Fin (σ + 1), j.1 = i.1 + 1 → psiE W.ψ (u.1.1 i j) = 1 := fun i j hij => by
    have hne : i ≠ j := fun e => by rw [e] at hij; omega
    have hs : u.1.1 i j ∈ idAt D (fun _ => True) := by
      have := hu i j
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
    refine PsiUnit.psiE_eq_one_of_local W.ψ W.ψ_std.1.1 hs fun v _ => ?_
    by_cases hv : v ∈ G.pl.S0
    · exact unipotent_character_trivial_at_S0 D hq T L μ0 hL sc G W M hM F hF σ h h' u hu hA v hv i j hij
    · exact unipotent_character_trivial_off_S0 D hq T L μ0 hL sc G W M hM F hF σ h h' u hA v hv i j hij
  unfold psiUni upSum
  refine Finset.sum_induction _ (fun x => psiE W.ψ x = 1) (fun a b ha hb => by rw [psiE_add, ha, hb, one_mul])
    (psiE_zero W.ψ) fun i _ => ?_
  refine Finset.sum_induction _ (fun x => psiE W.ψ x = 1) (fun a b ha hb => by rw [psiE_add, ha, hb, one_mul])
    (psiE_zero W.ψ) fun j _ => ?_
  split_ifs with hij
  · exact key i j hij
  · exact psiE_zero W.ψ
end GlobalTheory.UniStepFB
