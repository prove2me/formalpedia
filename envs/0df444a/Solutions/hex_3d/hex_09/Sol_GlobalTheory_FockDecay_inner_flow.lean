-- Prove2me | solution 1 for GlobalTheory.FockDecay.inner_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:06.997602+00:00
-- url     : https://prove2.me/submissions/a8b32f56-217b-4b32-b07f-f9827317889d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DilMonomial
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembers
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Theorems.hex_86.hex_1d.Thm_GlobalTheory_FockDecay_exp_diagP
import Theorems.hex_6a.hex_9b.Thm_GlobalTheory_FockDecay_exists_gauss
import Theorems.hex_02.hex_61.Thm_GlobalTheory_FockDecay_killed_dil
import Theorems.hex_57.hex_96.Thm_GlobalTheory_FockDecay_matG_mul_inv
import Theorems.hex_8a.hex_1b.Thm_GlobalTheory_FockDecay_pi_one
import Theorems.hex_43.hex_2b.Thm_GlobalTheory_FockDecay_covariance
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_FockDecay_act_lower
import Theorems.hex_f2.hex_37.Thm_GlobalTheory_FockDecay_adjZ_upper
import Theorems.hex_93.hex_cd.Thm_GlobalTheory_FockDecay_hasDerivAt_flow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_51.hex_98.Thm_GlobalTheory_FockDecay_diagonalElement_mem
import Theorems.hex_82.hex_f5.Thm_GlobalTheory_FockDecay_dil_zero
import Theorems.hex_59.hex_6f.Thm_GlobalTheory_RealPar_KStabLie_smul_mem_upq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDecay
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.FockAlg GlobalTheory.RealPar GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues Matrix
variable {p q n : ℕ} {T0 : GrpData (p * n + q * 0) (p * 0 + q * n)} {T1 : GrpData p q} {T2 : GrpData n 0}
namespace GlobalTheory.FockDecay
theorem _root_.solution (F : FockData T0 T1 T2) (σ : ℕ → ℝ) (hσ : ∀ i, min p q ≤ i → σ i = 0)
    {Ψ Φ : Pol p q n 0} (hΨ : KilledByPMinus Ψ) (hΦ : KilledByPMinus Φ) :
    inner ℂ (F.ι Φ) (F.π (T1.expt (diagP p q σ), 1) (F.ι (dil n (logCosh σ 1) Ψ))) =
      inner ℂ (F.ι Φ) (F.ι Ψ) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => inner ℂ (F.ι Φ)
      (F.π (T1.expt (t • diagP p q σ), 1) (F.ι (dil n (logCosh σ t) Ψ)))) 0 t := by
    intro t
    refine (HasDerivAt.inner ℂ (hasDerivAt_const t (F.ι Φ)) (hasDerivAt_flow F σ Ψ t)).congr_deriv ?_
    obtain ⟨B, C, h⟩ := exists_gauss σ hσ t
    have hg : matG T1 (T1.expt (t • diagP p q σ)) = hypMat p q σ t := by
      rw [← exp_diagP σ hσ t]
      exact T1.expt_cov _ (KStabLie.smul_mem_upq (diagonalElement_mem p q σ).1 t)
    have h1 := covariance F (T1.expt (t • diagP p q σ))
      (diagP p q σ + tanhDiag p q σ t - Matrix.fromBlocks 0 0 C 0) (dil n (logCosh σ t) Ψ) Φ
    rw [← hg] at h
    rw [h, Matrix.mul_assoc, matG_mul_inv, Matrix.mul_one, adjZ_upper, act_lower hΦ, map_zero, inner_zero_left,
      map_sub, LinearMap.sub_apply, act_lower (killed_dil _ hΨ), sub_zero] at h1
    rw [h1, inner_zero_left, add_zero]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have h0 : (logCosh σ 0 : Ix p q → ℝ) = 0 := by
    funext a; simp [logCosh]
  simpa only [one_smul, zero_smul, T1.expt_zero, pi_one, h0, dil_zero] using h
end GlobalTheory.FockDecay
