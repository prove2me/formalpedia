-- Prove2me | solution 1 for GlobalTheory.ThetaAlgebraic.taylor_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:25.188133+00:00
-- url     : https://prove2.me/submissions/bb74d7b0-d529-475d-988a-f20bb4e3314c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrtStatement
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDualStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_2e.hex_70.Thm_GlobalTheory_ThetaAlgebraic_exp_rat_mem
import Theorems.hex_d4.hex_b6.Thm_GlobalTheory_ThetaAlgebraic_Gen_coefIn
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_ThetaAlgebraic_qH_nsmul
import Theorems.hex_7a.hex_ad.Thm_GlobalTheory_ThetaAlgebraic_sat_of_nsmul
import Theorems.hex_e8.hex_15.Thm_GlobalTheory_ThetaAlgebraic_delta_mem_rationalIdealLattice
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ThetaAlgebraic_smul_embV_mem
import Theorems.hex_b2.hex_29.Thm_GlobalTheory_ThetaAlgebraic_la_le
import Theorems.hex_88.hex_8d.Thm_GlobalTheory_ThetaAlgebraic_integral_la
import Theorems.hex_a4.hex_7c.Thm_GlobalTheory_ThetaAlgebraic_Good_coefIn
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_9d.hex_48.Thm_GlobalTheory_ThetaAlgebraic_im_rat
import Theorems.hex_1e.hex_f3.Thm_GlobalTheory_ThetaAlgebraic_qH_rat
import Theorems.hex_71.hex_91.Thm_GlobalTheory_ThetaAlgebraic_Good_transl
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_ThetaAlgebraic_Good_iop
import Theorems.hex_d5.hex_47.Thm_GlobalTheory_ThetaAlgebraic_good_theta
import Theorems.hex_90.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_pow_smul_liftY
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_ee.hex_39.Thm_GlobalTheory_T_forall_use1
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaAlgebraic
variable {D : D7} {N N' : ℕ}
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
variable {r : ℕ} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
variable {cc δ}
namespace GlobalTheory.ThetaAlgebraic
theorem _root_.solution : ∀ D : D7, useAlg D := by
  intro D cc δ hC t0 ht N N' L L' hL hL' _ G hE
  have hG : admG1 D := (GlobalTheory.InducedType.induced_type D).1
  have hU : use1 D := GlobalTheory.T.forall_use1 D
  obtain ⟨b, κ, hb, hκ, rfl⟩ := hE
  have hg := ((good_theta hG hU hC hb ht).iop hG hC hb (LaB D (tor0 D cc δ) b) _
    (la_le cc δ hG hb L L')).const_mul hκ.1
  have hQ : ∀ x, LaQ D (tor0 D cc δ) L L' x → x ∈ sat (LaB D (tor0 D cc δ) b) := by
    rintro x ⟨m, hm, hx⟩
    exact sat_of_nsmul hm (la_le cc δ hG hb L L' hx)
  refine ⟨hg.coefIn, fun x hx => (hg.transl hG hC hb (hQ x hx)).coefIn, fun k a t ha hta => ?_,
    fun L₁ L₁' _ _ => (hg.iop hG hC hb _ _ (la_le cc δ hG hb L₁ L₁')).coefIn, ?_⟩
  · exact (Good.sum _ _ fun j _ => (hg.transl hG hC hb (hQ _ (hta j))).const_mul (ha j)).coefIn
  · intro p hp lam _ _ r b' n ε Φ hb' _ _ hΦ
    have hd := delta_mem_rationalIdealLattice cc δ hC.1.1
    refine Good.coefIn (cc := cc) (δ := δ) (b := b)
      (Good.const_mul (Good.sum _ _ fun a _ => Good.const_mul (Good.sum _ _ fun y _ => ?_)
      (hΦ _)) (inv_mem (pow_mem (natCast_mem _ _) _)))
    have hy : liftY D (tor0 D cc δ) δ p n ε b' y ∈ sat (LaB D (tor0 D cc δ) b) :=
      smul_embV_mem cc δ hG hb hd _
    have ha : vecN D (tor0 D cc δ) δ p n b' a ∈ sat (LaB D (tor0 D cc δ) b) :=
      smul_embV_mem cc δ hG hb hd _
    refine Good.const_mul (Good.const_mul (hg.transl hG hC hb hy) ?_) (inv_mem ?_)
    · unfold wPh
      split_ifs
      · obtain ⟨q, hq⟩ := qH_rat hG hC hb hy
        rw [hq]
        simpa using exp_rat_mem q
      · obtain ⟨m, hm⟩ := integral_la cc δ hG hC hL hL' _
          (pow_smul_liftY hG hp.out.ne_zero n ε hb'.2 y)
        rw [qH_nsmul] at hm
        obtain ⟨k, m', -, e⟩ := Classical.epsilon_spec (p := fun s : ℂ => ∃ (k : ℕ) (m : ℤ),
          (p : ℝ) ^ k * qH D (tor0 D cc δ) (liftY D (tor0 D cc δ) δ p n ε b' y) = (m : ℝ) ∧
            s = (-1 : ℂ) ^ m) ⟨_, n * 2, m, by rw [← hm]; push_cast; ring, rfl⟩
        rw [e]
        exact zpow_mem (neg_mem (one_mem _)) _
    · obtain ⟨q, hq⟩ := im_rat hG hC hb ha hy
      rw [kap, hq]
      convert exp_rat_mem (-2 * q) using 2
      push_cast
      ring
end GlobalTheory.ThetaAlgebraic
