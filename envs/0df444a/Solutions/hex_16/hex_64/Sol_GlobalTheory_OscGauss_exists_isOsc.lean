-- Prove2me | solution 1 for GlobalTheory.OscGauss.exists_isOsc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:33.471315+00:00
-- url     : https://prove2.me/submissions/5e78a5f1-8606-4073-8219-e9c1bd7c07ca

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVectorStatement
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerGaussianVectorsFockSpaceStatement
import Definitions.hex_94.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractionsStatement
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianInnerEqInvariantKernelStatement
import Definitions.hex_26.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRepOfActionOnTotalFamilyStatement
import Definitions.hex_ab.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseSpanCoherentVectorsFockStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOfWeakDerivOnInvariantTotalSetStatement
import Definitions.hex_1e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOscillatorGaussianKernelRightStatement
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquationsStatement
import Definitions.hex_ad.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtInnerPolynomialMovingGaussianStatement
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerLieActionAdjointGaussianPolynomialStatement
import Definitions.hex_3b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentityStatement
import Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorRepresentationUnitaryCover
import Theorems.hex_c7.hex_6c.Thm_GlobalTheory_OscGauss_vec_base
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_OscGauss_dense_vec
import Theorems.hex_f1.hex_a0.Thm_GlobalTheory_OscGauss_exists_rep
import Theorems.hex_8b.hex_07.Thm_GlobalTheory_OscGauss_expt_inv
import Theorems.hex_28.hex_b3.Thm_GlobalTheory_OscGauss_neg_mem_upq
import Theorems.hex_0c.hex_b9.Thm_GlobalTheory_OscGauss_adjZ_neg
import Theorems.hex_fb.hex_f7.Thm_GlobalTheory_OscGauss_hasDerivAt_inner_act
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_e6.hex_e1.Thm_GlobalTheory_OscGauss_IsNeg_posDef
import Theorems.hex_59.hex_6f.Thm_GlobalTheory_RealPar_KStabLie_smul_mem_upq
import Theorems.hex_a2.hex_b6.Thm_GlobalTheory_T_hasDerivAt_of_weak_deriv_on_invariant_total_set
import Theorems.hex_7e.hex_c4.Thm_GlobalTheory_TotalFamilyRep_exists_rep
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
attribute [local simp] GlobalTheory.FockSeq.diag_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss
variable {P Q : ℕ}
namespace GlobalTheory.OscGauss
theorem _root_.solution (P Q : ℕ) (T0 : GrpData P Q) (F : Fock (Ix P Q)) :
    ∃ Om : T0.G →* (F.H →L[ℂ] F.H), IsOsc T0 F Om := by
  obtain ⟨π, h1, h2, h3⟩ := exists_rep T0 F
  refine ⟨π, h1, h2, fun Z hZ f => ?_⟩
  refine GlobalTheory.T.hasDerivAt_of_weak_deriv_on_invariant_total_set F.H (fun t => π (T0.expt (t • Z))) (Set.range (vec F)) _ _ ?_ (fun s t => ?_) (fun t => h1 _)
    (fun y => (h2 y).comp (T0.expt_cont.comp_continuous (by fun_prop)
      fun t => RealPar.KStabLie.smul_mem_upq hZ t)) (dense_vec F) ?_ ?_
  · simp [T0.expt_zero]
  · simp only [T0.expt_add Z hZ, map_mul]
  · rintro t _ ⟨p, rfl⟩
    exact ⟨_, (h3 _ p).symm⟩
  · rintro _ ⟨p, rfl⟩
    have e : vec F p = vec F (base (p.1 * scal p.2.1.1 p.2.2.1 p.2.2.2) p.2.1.2.posDef
      (linX p.2.1.1 p.2.2.1 p.2.2.2)) := by rw [vec_base, vec]
    have h4 := hasDerivAt_inner_act T0 F (neg_mem_upq hZ) f (p.1 * scal p.2.1.1 p.2.2.1 p.2.2.2) p.2.1.2.posDef
      (linX p.2.1.1 p.2.2.1 p.2.2.2)
    simp only [← h3, ← e, adjZ_neg hZ] at h4
    refine h4.congr_of_eventuallyEq (.of_forall fun t => ?_)
    have iso := (⟨(π (T0.expt (t • Z)) : F.H →ₗ[ℂ] F.H), h1 _⟩ : F.H →ₗᵢ[ℂ] F.H).inner_map_map (F.ι f)
      (π (T0.expt (t • -Z)) (vec F p))
    simp only [← iso]
    change _ = inner ℂ (π _ _) (π _ (π _ _))
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← expt_inv T0 hZ, mul_inv_cancel, map_one,
      ContinuousLinearMap.one_apply]
end GlobalTheory.OscGauss
