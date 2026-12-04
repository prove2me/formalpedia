-- Prove2me | solution 1 for GlobalTheory.HWLCris.exists_acris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:47:42.956379+00:00
-- url     : https://prove2.me/submissions/6d1e42b8-3b27-476b-beb7-d8d39748d4f2

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAndEventuallySubMemLat
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_18.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGalois
import Theorems.hex_68.hex_f9.Thm_GlobalTheory_HWLCris_alg_alg
import Theorems.hex_43.hex_17.Thm_CrisRestriction_Bridge_CrisIncl_exists_restrict
import Theorems.hex_86.hex_69.Thm_DividedPowerFiltrationIff_Bridge_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_a8.Thm_GlobalTheory_CrisIncl_exists_restrict
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends
import Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
import Theorems.hex_96.hex_11.Thm_GlobalTheory_Decompl_LAdic_good_of_complete
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_05.hex_b9.Thm_GlobalTheory_ExpImage_io_apply
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_81.hex_a6.Thm_GlobalTheory_MemLoc_CrisUnique_ev_aDp
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_38.hex_34.Thm_GlobalTheory_MemLoc_Model_core_isEps
import Theorems.hex_7d.hex_87.Thm_GlobalTheory_MemLoc_TiedUnif_alg_mem_FilD
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_MemLoc_TiedUnif_ev_aDp
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_MemLoc_core_isEps
import Theorems.hex_81.hex_92.Thm_GlobalTheory_MemLoc_exists_mu_pow_div
import Theorems.hex_c8.hex_f2.Thm_GlobalTheory_MemLoc_locAinf_actW
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_RingIface_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_7c.hex_85.Thm_P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
import Theorems.hex_9a.hex_da.Thm_P2M_GlobalTheory_BdRQuot_eD__A_3c4ec19135db
import Theorems.hex_ba.hex_49.Thm_P2M_GlobalTheory_MemLoc_TiedUnif_eD__A_55de962ffb36
import Theorems.hex_66.hex_aa.Thm_P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.MemLoc GlobalTheory.ExpImage
open scoped Formalism.Per
open GlobalTheory GlobalTheory.HWLCris
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HWLCris
theorem _root_.solution (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) :
    ∃ (W : Type) (_ : CommRing W) (a : Ainf l →+* W) (c : W →+* P.R.B) (φ : W →+* W)
      (γ : GQ l → (W →+* W)) (t : W), GlobalTheory.Decompl.LAdic.Good l W ∧ (∀ w, c (a w) = AI.ιA w) ∧
      (∀ w, φ (a w) = a (WittVector.frobenius w)) ∧ (∀ x, c (φ x) = P.φB (c x)) ∧
      (∀ g w, γ g (a w) = a (AI.actW g w)) ∧ (∀ g x, c (γ g x) = P.actQ g (c x)) ∧ c t = P.tB ∧
      (l : W) ∣ a AI.μ ^ (l - 1) ∧
      (∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ u z : W, ((n.factorial : ℕ) : W) * u =
        ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : W) * a AI.μ ^ (k + 1) ∧
        t - u = (l : W) ^ r * z) ∧
      ∀ m : ℕ, ∃ N : ℕ, ∀ x : W, (l : P.R.BdR) ^ N * P.ιB (c x) ∈ Lat AI m 0 := by
  obtain ⟨C, hC⟩ := FitsEx.exists_fits l P AI T
  have he : IsEps AI.ε := hC.ε ▸ core_isEps l C
  have hlog : IsLogA AI.ε C.t := hC.ε ▸ C.t_log
  have hc : ∀ x, T.eB ((T.eB.symm.toRingHom.comp (algebraMap (Per.Acris l) (Per.Bcris l))) x) =
      algebraMap (Per.Acris l) (Per.Bcris l) x := fun x => T.eB.apply_symm_apply _
  haveI := (acris_basic l).1
  refine ⟨Per.Acris l, inferInstance, algebraMap (Per.Ainf l) (Per.Acris l),
    T.eB.symm.toRingHom.comp (algebraMap (Per.Acris l) (Per.Bcris l)), phiA l, fun g => sigA g, C.t,
    GlobalTheory.Decompl.LAdic.good_of_complete l _ (acris_basic l).2.1, fun w => T.eB.injective ?_, fun w => ?_,
    fun x => T.eB.injective ?_, fun g w => ?_, fun g x => T.eB.injective ?_, T.eB.injective ?_, ?_,
    fun r => ?_, fun m => ?_⟩
  · rw [hc, T.ιA]
    exact (GlobalTheory.RingIface.aB_eq_alg l w).symm
  · rw [← GlobalTheory.RingBasics.φA_apply]
    exact (GlobalTheory.CrisMaps.phiA_extends l).alg w
  · rw [T.frob, hc, hc]
    exact ((ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.2 x).symm
  · rw [locAinf_actW]
    exact (GlobalTheory.CrisMaps.sigA_extends g).alg w
  · rw [T.actB, hc, hc]
    exact ((ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.1 g x).symm
  · rw [hc, hC.t]
    rfl
  · obtain ⟨w, hw, -⟩ := exists_mu_pow_div l AI.ε he.1
    have hw' : ((l : ℕ) : Per.Acris0 l) * w =
        algebraMap (Per.Ainf l) (Per.Acris0 l) (mu AI.ε) ^ (l - 1) :=
      Subtype.ext (by simpa using hw)
    have h2 := congrArg (algebraMap (Per.Acris0 l) (Per.Acris l)) hw'
    rw [map_mul, map_natCast, map_pow, alg_alg] at h2
    exact ⟨_, h2.symm⟩
  · obtain ⟨N, hN⟩ := hlog r
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨s, hs, z, hz⟩ := hN n hn
    refine ⟨_, z, ?_, hz⟩
    have hs' : ((n.factorial : ℕ) : Per.Acris0 l) * s =
        ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : Per.Acris0 l) *
          (algebraMap (Per.Ainf l) (Per.Acris0 l) (mu AI.ε)) ^ (k + 1) := by
      apply Subtype.val_injective
      rw [← Subalgebra.val_apply, ← Subalgebra.val_apply]
      simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, AlgHom.commutes]
      exact hs
    have h2 := congrArg (algebraMap (Per.Acris0 l) (Per.Acris l)) hs'
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, alg_alg] at h2
    exact h2
  · obtain ⟨j, hj, -, hb⟩ := GlobalTheory.CrisIncl.exists_restrict l _ T.incl
    obtain ⟨N, hN⟩ := hb m
    refine ⟨N, fun x => ?_⟩
    obtain ⟨a, h'⟩ := hN x
    refine ⟨a, ?_⟩
    have h1 : T.eD (P.ιB ((T.eB.symm.toRingHom.comp (algebraMap (Per.Acris l) (Per.Bcris l))) x)) =
        algebraMap (Per.BdRp l) (Per.BdR l) (j x) := hj x
    rw [T.fil, pow_zero, one_mul, map_sub, map_mul, map_pow, map_natCast, h1, io_apply,
      TiedUnif.eD_ιA T, ← map_natCast (algebraMap (Per.BdRp l) (Per.BdR l)), ← map_pow, ← map_mul,
      ← map_sub]
    refine TiedUnif.alg_mem_FilD m ?_
    rw [GlobalTheory.RingIface.mem_filtration_iff_mem_kerTheta_pow, map_sub, h', TiedUnif.ev_aDp, sub_self]
end GlobalTheory.HWLCris
