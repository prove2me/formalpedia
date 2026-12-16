-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.RcHyp.hyps_of_isTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:31:35.761205+00:00
-- url     : https://prove2.me/submissions/15b2c4e9-1ca4-413c-9144-778d070d67f8

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_c5.hex_b2.Def_Formalism_LocalToGlobal_Columns_KernelEquivCharacterTrivialTuple
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvGSDOkOfEqOne
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_76.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnPeriodLatticeVacuumSmooth
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_a2.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkEqcar
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_72.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedNormalForms
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationDatumOkBaseTuple
import Theorems.hex_c8.hex_aa.Thm_GlobalTheory_Mem_Col2_TC_RcHyp_idxMatNF_of_isTw
import Theorems.hex_26.hex_2c.Thm_GlobalTheory_Mem_Col2_TC_RcHyp_evaluationDatum_ok_baseTuple
import Theorems.hex_22.hex_26.Thm_GlobalTheory_Mem_Col2_TC_RcHyp_chTh_ok_chi
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_ae.hex_85.Thm_GlobalTheory_GO_TwEquiv_kerEquivC
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_Mem_Col2_KerRat_chF_ok
import Theorems.hex_bf.hex_10.Thm_GlobalTheory_Mem_Col2_KerRat_kerEquivC
import Theorems.hex_f7.hex_1d.Thm_GlobalTheory_Mem_Col2_TC_IsTw_chF_ok
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.RcHyp
namespace GlobalTheory.Mem.Col2.TC.RcHyp
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), I.IsTw → ColIn.JetsIn I → ∀ (χ : Submodule (𝓞 B.host.E) B.host.E → ℂ), (∀ 𝔞, TaylorLogMetric.N1 (I.rec7 l Z) 𝔞 → χ 𝔞 = I.chi 𝔞) → ∀ (a : I.ι) (u : B.Word), (∀ j, (chF (Pr := B.primes X) B.wts I.sel (I.tup a) (I.idx a) u j).Ok) ∧ (evGSD (Pr := B.primes X) B.wts I.Ch I.sel (I.tup I.mu0) I.Ps u).Ok ∧ GlobalTheory.QNF.IdxMatNF (I.idx a) ∧ ∀ b hY, KerEquivC (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) (I.J.amb B χ) u (B.R.m - 2) b hY I.Ps := by
  intro B X I h _ l Z ht hJ χ hχ a u
  obtain ⟨hX, hPr, -⟩ := base_fields_primes_ok B X
  exact ⟨ht.chF_ok h B.wts a u, evaluationDatum_ok_baseTuple I u, idxMatNF_of_isTw I h ht a, fun b hY =>
    KerRat.kerEquivC (Pr := B.primes X) B.wts (I.J.amb B χ) u hX hPr h.sel_ok ⟨h.T_mem u, h.g_mem⟩ (h.idx_ok a) (h.sharp a)
      (chTh_ok_chi I h l Z hJ χ hχ a u) b hY⟩
end GlobalTheory.Mem.Col2.TC.RcHyp
