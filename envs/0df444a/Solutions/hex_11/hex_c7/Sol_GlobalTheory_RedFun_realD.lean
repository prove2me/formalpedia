-- Prove2me | solution 1 for GlobalTheory.RedFun.realD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:03.540611+00:00
-- url     : https://prove2.me/submissions/fb00b6cd-a106-4e7d-ad84-b3a7d38f1d4b

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Theorems.hex_07.hex_84.Thm_GlobalTheory_RedFun_exists_pres_tensor
import Theorems.hex_b7.hex_b3.Thm_GlobalTheory_RedFun_gRW_one
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_2a.hex_b7.Thm_GlobalTheory_CycRing_exists_cyclotomic
import Theorems.hex_9c.hex_12.Thm_GlobalTheory_EtaleExact_isUnit_or_dvd_pow
import Theorems.hex_74.hex_44.Thm_GlobalTheory_EtaleExact_map_ne_top_of_tie
import Theorems.hex_44.hex_26.Thm_GlobalTheory_EtaleExact_sep_RW
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_db.hex_93.Thm_GlobalTheory_HerrClass_gRW_mul
import Theorems.hex_e3.hex_1b.Thm_GlobalTheory_HerrClass_phi_gRW
import Theorems.hex_a2.hex_0d.Thm_GlobalTheory_RedAct_gamma_action_reduction
import Theorems.hex_73.hex_66.Thm_GlobalTheory_T_fixed_of_fixed_by_delta_gamma_lifts
import Theorems.hex_48.hex_44.Thm_GlobalTheory_T_frobenius_fixed_tensor_eq_constant
import Theorems.hex_4c.hex_c3.Thm_GlobalTheory_T_idempotent_witt_tilt_eq_zero_of_residue_zero
import Theorems.hex_f1.hex_7e.Thm_P2M_GlobalTheory_T_exists_letter_bijection__b6c8e6458e4a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
open GlobalTheory.TopSteps Formalism.BasicNotions.Loc
namespace GlobalTheory.RedFun
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (H : LocHW l P) (E : LocFon l P AI H) (S : TopSit P), S.RealD H := by
  intro l _ P AI H E S k _ _ _ hk
  obtain ⟨R, ι, hι, hv⟩ := GlobalTheory.CycRing.exists_cyclotomic l k S.hyp.1.1
  obtain ⟨⟨γ, hγ1, hγ2⟩, e, he⟩ := GlobalTheory.RedAct.gamma_action_reduction H S k
  obtain ⟨τ, t1, t2, t3⟩ := GlobalTheory.T.exists_letter_bijection' H S
  obtain ⟨hc, hden⟩ := GlobalTheory.T.fixed_of_fixed_by_delta_gamma_lifts AI H S k hk
  have hp : (P.PD S.K).p = l := P.PD_p S.K
  obtain ⟨_, -⟩ := GlobalTheory.FinExtIntegers.dvr_complete S.LL
  have hm := EtaleExact.map_ne_top_of_tie (E.E S.K 1 S.LL S.hyp.1.2.1.2.2).tie
    (by rw [hp]; exact EtaleExact.isUnit_or_dvd_pow P S.LL) (by rw [hp]; exact EtaleExact.sep_RW S.LL)
  obtain ⟨F, hF⟩ := exists_pres_tensor (E.E S.K 1 S.LL S.hyp.1.2.1.2.2).tie Subtype.val_injective hm l hp
    S.Γ.lam hk.1 hk.2 S.hyp.1.2.2.2.2.2.ne_zero (GlobalTheory.T.idempotent_witt_tilt_eq_zero_of_residue_zero P S.LL k S.Γ.lam hk.1 hk.2)
    (fun g h => HerrClass.gRW_mul AI S.LL g h) (gRW_one AI S.LL) (fun g => HerrClass.phi_gRW AI S.LL g)
    (GlobalTheory.T.frobenius_fixed_tensor_eq_constant S.LL k) R ι hι hv e he hc γ hγ2 (hden γ hγ1) τ t1 t3
  exact ⟨R, ι, hι, F, τ, γ, t2, hγ1, hF⟩
end GlobalTheory.RedFun
