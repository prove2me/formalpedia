-- Prove2me | solution 1 for GlobalTheory.FieldSize.log_sizes_of_isRay_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:01.287539+00:00
-- url     : https://prove2.me/submissions/f57e1e14-08ef-4030-a4b1-1960fc542731

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberLeAbsDiscrOfFinrankEqTwo
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeWeberRay
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_20.Thm_GlobalTheory_DifferentBound_natCast_mul_finrank_mem_differentIdeal
import Theorems.hex_cb.hex_33.Thm_GlobalTheory_FieldSize_RayDegree_finrank_le
import Theorems.hex_83.hex_1c.Thm_GlobalTheory_classNumber_le_four_mul_abs_discr
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_log_rootDiscr_le_of_natCast_mem_differentIdeal
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.FieldSize
namespace GlobalTheory.FieldSize
theorem _root_.solution (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M]
    [NumberField M] [Algebra K M] [IsAbelianGalois K M] (h2 : Module.finrank ℚ K = 2) (n : ℕ) (hn : 0 < n)
    (hR : IsRay M (Ideal.span {(n : 𝓞 K)})) :
    Real.log (Module.finrank ℚ M) ≤ Real.log (8 * |(discr K : ℝ)|) + 2 * Real.log n ∧
      Real.log |((discr M : ℤ) : ℝ)| / Module.finrank ℚ M ≤
        Real.log (4 * |(discr K : ℝ)|) + Real.log |(discr K : ℝ)| / 2 + 3 * Real.log n := by
  have hq : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  have hE : IsEmpty (K →+* ℝ) := ⟨fun φ =>
    IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ) (by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      simp)⟩
  have h1 := GlobalTheory.FieldSize.RayDegree.finrank_le K M _ hq hR
  rw [Fintype.card_eq_zero, pow_zero, mul_one, Ideal.absNorm_span_natCast, RingOfIntegers.rank, h2] at h1
  have hcl := GlobalTheory.classNumber_le_four_mul_abs_discr K h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : (0 : ℝ) < |((discr K : ℤ) : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have hr : 0 < Module.finrank K M := Module.finrank_pos
  have hr' : (0 : ℝ) < Module.finrank K M := by exact_mod_cast hr
  have h3 : (Module.finrank K M : ℝ) ≤ 4 * |(discr K : ℝ)| * (n : ℝ) ^ 2 := by
    have : (Module.finrank K M : ℝ) ≤ (classNumber K : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h1
    exact this.trans (mul_le_mul_of_nonneg_right hcl (by positivity))
  have h4 : (Module.finrank ℚ M : ℝ) = 2 * Module.finrank K M := by
    rw [← Module.finrank_mul_finrank ℚ K M, h2]; push_cast; ring
  have h5 := Real.log_le_log hr' h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
  refine ⟨?_, ?_⟩
  · rw [h4, show 8 * |(discr K : ℝ)| = 2 * (4 * |(discr K : ℝ)|) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (x := 2) (by positivity) (by positivity)]
    push_cast at h5
    linarith
  · have h6 := GlobalTheory.DifferentBound.natCast_mul_finrank_mem_differentIdeal K M n hn (fun 𝔭 h => hR.1 𝔭 (fun hd => h (by
      rwa [Ideal.dvd_span_singleton] at hd)))
    have h7 := GlobalTheory.log_rootDiscr_le_of_natCast_mem_differentIdeal K M _ (Nat.mul_pos hn hr) h6
    rw [h2, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h7
    push_cast at h5 h7
    linarith
end GlobalTheory.FieldSize
