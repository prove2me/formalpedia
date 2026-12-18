-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.kerEnt_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:51:14.688795+00:00
-- url     : https://prove2.me/submissions/c6fceecd-7264-41ee-b313-268d0054d643

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNatCastEqOne
import Definitions.hex_24.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdOfMemSupport
import Definitions.hex_51.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntryHypOfTrueColumnChoicesStatement
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_a3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DtTiedTrue
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_41.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoThreeOfOfDeterminantCharacterFiniteOrderType
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedThKerEntC
import Theorems.hex_3d.hex_31.Thm_GlobalTheory_Mem_Col2_KerEntTrue_rhoAlg_std
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_2e.Thm_GlobalTheory_KForm_EntTrue_rhoAlg_std
import Theorems.hex_3b.hex_12.Thm_GlobalTheory_KerRescale_adaptedTh_kerEntR
import Theorems.hex_c3.hex_30.Thm_GlobalTheory_KerRescale_tauEmb_mem
import Theorems.hex_ab.hex_2d.Thm_GlobalTheory_KerRescale_tieR_un
import Theorems.hex_23.hex_fb.Thm_GlobalTheory_Mem_Col2_TC_AdaptedBases_dgenUnitAd
import Theorems.hex_57.hex_ff.Thm_GlobalTheory_Mem_Col2_TC_AdaptedBases_exists_sys
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_T_kernelEntryHyp_of_trueColumnChoices
import Theorems.hex_a8.hex_c3.Thm_GlobalTheory_T_toy_entPl_canOnto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l) (Y : DivX (I.rec7 l Z)) (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)) (Pl : Examples₂.EntPl (I.rec7 l Z)), I.QpIs Y.Qp → I.StdO l Z Y.Qp O → (∀ u a i, i < B.R.m → UnfIsAll (O u a) i) → ColIn.JetsIn I → ∃ E : KerEnt (I.rec7 l Z) Y (I.tw l l0 Z), E.lam = Pl.lam ∧ EntOk E O := by
  intro B X I hok hp l Z l0 Y O Pl hq hs hu hj
  choose Pm h1 h2 h3 using AdaptedBases.exists_sys Pl O
  have hU := AdaptedBases.dgenUnitAd Pl O
  have hB : BasOk Pl O (fun u μ w i c τ => (Pm w u μ i c τ).map (Formalism.MainNotions.TaylorLogMetric.tauEmb _ (Pl.lam w) τ)) :=
    fun u μ w i hi c τ => h1 w u μ i hi c τ
  have hC := GlobalTheory.T.toy_entPl_canOnto _ Pl
  have h := GlobalTheory.T.kernelEntryHyp_of_trueColumnChoices I hok hp l Z l0 Y O Pl _ hq hs hB
    (fun u a w _ i _ c τ j k => GlobalTheory.KerRescale.tauEmb_mem Pl w τ (Pm w u a i c τ j k)) hu hj
  exact ⟨GlobalTheory.KerRescale.kerEntR Pl O _ (GlobalTheory.KerRescale.adUnit Pl O) (GlobalTheory.KerRescale.norm_adUnit Pl O hU) h, rfl,
    ⟨fun u μ w _ => GlobalTheory.KerRescale.tieR Pl O _ _ _ hB hC h u μ w,
      fun u μ w _ => GlobalTheory.KerRescale.tieR_un Pl O _ _ _ hB hC h u μ (KerEntTrue.rhoAlg_std I hok hp l Z hs u μ) w⟩,
    GlobalTheory.KerRescale.adaptedTh_kerEntR Pl O hU Pm h1 h2 h3 h⟩
end GlobalTheory.Mem.Col2.TC
