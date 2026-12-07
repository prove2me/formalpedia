-- Prove2me | solution 2 for GlobalTheory.WinLift.Top.window_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:35:31.963646+00:00
-- url     : https://prove2.me/submissions/162cc7c6-7f19-4938-878c-dd43e29bc74f

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinf
import Definitions.hex_24.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnitStatement
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobeniusStatement
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_84.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTauStatement
import Definitions.hex_6f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameInvariantEqZeroOfTauDvdStatement
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Definitions.hex_11.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMatrixLiftModTauAinfStatement
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentInvTransposeBlockFrobeniusAinfOfFrameStatement
import Definitions.hex_77.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentBlockFrobeniusXiAinfOfFrameBlockPStatement
import Definitions.hex_20.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSolutionOfApproxModPhiXiMuStatement
import Definitions.hex_80.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdLiftOfFrameMatrixEquationStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftSolvesModFrobXiMuStatement
import Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeLiftSolvesModFrobXiMuStatement
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobXiEigenvectorEqOfFrameImageEqStatement
import Definitions.hex_4a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionCongrEqTransposeMulStatement
import Definitions.hex_bc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionMulCongrGmTransposeStatement
import Definitions.hex_88.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WindowLiftToFontaineAinfMatrices
import Theorems.hex_12.hex_e9.Thm_GlobalTheory_WinLift_Top_c_lift
import Theorems.hex_4b.hex_e9.Thm_GlobalTheory_WinLift_Top_c_nilF
import Theorems.hex_18.hex_81.Thm_GlobalTheory_WinLift_Top_c_nilG
import Theorems.hex_27.hex_1e.Thm_GlobalTheory_WinLift_Top_c_solve
import Theorems.hex_9d.hex_be.Thm_GlobalTheory_WinLift_Top_c_modtau
import Theorems.hex_51.hex_b4.Thm_GlobalTheory_WinLift_Top_c_divF
import Theorems.hex_19.hex_da.Thm_GlobalTheory_WinLift_Top_c_divG
import Theorems.hex_a8.hex_a7.Thm_GlobalTheory_WinLift_Top_c_eig
import Theorems.hex_03.hex_1d.Thm_GlobalTheory_WinLift_Top_c_cmpF
import Theorems.hex_b7.hex_78.Thm_GlobalTheory_WinLift_Top_c_cmpG
import Theorems.hex_a3.hex_ce.Thm_GlobalTheory_WinLift_Top_frob_phiInv
import Theorems.hex_13.hex_17.Thm_GlobalTheory_WinLift_Top_phiInv_frob
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_WinLift_Top_blk_mul_blk
import Theorems.hex_a3.hex_b8.Thm_GlobalTheory_WinLift_Top_blk_same
import Theorems.hex_2c.hex_10.Thm_GlobalTheory_WinLift_Top_blk_transpose
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_WinLift_Top_blk_map
import Theorems.hex_b7.hex_f7.Thm_GlobalTheory_WinLift_Top_c_nilCong
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_c7.hex_83.Thm_GlobalTheory_AinfXi_isDomain_ainf
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_1e.hex_fc.Thm_GlobalTheory_CmpB_blk_transpose
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_65.hex_23.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_mul
import Theorems.hex_95.hex_32.Thm_GlobalTheory_PrismHodge_isDomain_ainf
import Theorems.hex_cd.hex_e4.Thm_GlobalTheory_Sandwich_Model_theta_mu
import Theorems.hex_ff.hex_73.Thm_GlobalTheory_T_exists_ainf_frame_lift_twisted_frobenius
import Theorems.hex_0a.hex_5a.Thm_GlobalTheory_T_frobenius_xi_eq_p_mul_unit
import Theorems.hex_41.hex_f1.Thm_GlobalTheory_T_isIso_windows_of_matrix_congr_mod_tau
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_TauUniq_blk_mul_blk
import Theorems.hex_57.hex_02.Thm_GlobalTheory_TauUniq_theta_tau
import Theorems.hex_6e.hex_57.Thm_GlobalTheory_WinLift_frob_mu
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_WinLift_theta_frob_xi
import Theorems.hex_52.hex_98.Thm_GlobalTheory_WinLift_theta_mu
import Theorems.hex_28.hex_34.Thm_GlobalTheory_WinLift_theta_tau
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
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
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WinLift GlobalTheory.WinLift.Top
namespace GlobalTheory.WinLift.Top
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (d k h : ℕ) (U : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B) (Y : Matrix (Fin d ⊕ Fin k) (Fin h) F.B) (Gm : Matrix (Fin h) (Fin d ⊕ Fin k) F.B), IsUnit U ∧ Y.map F.σ = blk d k (p : F.B) 1 * U.transpose * Y ∧ U * blk d k (p : F.B) 1 * (Gm.transpose.map F.σ) = (p : F.B) • Gm.transpose ∧ Gm * Y = F.a (Sandwich.mu ε) • (1 : Matrix (Fin h) (Fin h) F.B) ∧ (∀ i m, F.θ (Y (Sum.inl i) m) = 0) ∧ (∀ m j, F.θ (Gm m (Sum.inr j)) = 0) ∧ IsNil F.θ F.σ (U * blk d k (p : F.B) 1) ∧ IsNil F.θ F.σ (U.transpose⁻¹ * blk d k 1 (p : F.B)) → ∃ (Fa : Matrix (Fin d ⊕ Fin k) (Fin h) (Ainf p O)) (Ga : Matrix (Fin h) (Fin d ⊕ Fin k) (Ainf p O)) (Ψ Ψ' : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)), Ga * Fa = Sandwich.mu ε • (1 : Matrix (Fin h) (Fin h) (Ainf p O)) ∧ Fa = Ψ * Fa.map (phiInv p O) ∧ Ψ * Ψ' = xi ε • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)) ∧ (∀ i m, WittVector.fontaineTheta O p (Fa i m) = F.θ (Y i m)) ∧ ∀ m i, WittVector.fontaineTheta O p (Ga m i) = F.θ (Gm m i) := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε F d k h U Y Gm hyp
  obtain ⟨hU, hY, hG, hGY, hYθ, hGθ, hN1, hN2⟩ := hyp
  haveI : IsDomain (Ainf p O) := GlobalTheory.AinfXi.isDomain_ainf hv
  have hθτ : F.θ F.τ = 0 := theta_tau F hv hε
  have hξ0 : WittVector.frobenius (xi ε) ≠ 0 := by
    intro h0
    have h1 := theta_frob_xi hv hε
    rw [h0, map_zero] at h1
    have h2 := congrArg (algebraMap O C) h1
    rw [map_zero, map_natCast] at h2
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2.symm
  obtain ⟨V, hV, hUV⟩ := c_lift p C v O hv ε hε F _ U hU
  obtain ⟨F0, F1, hF0⟩ : ∃ F0 F1 : Matrix (Fin d ⊕ Fin k) (Fin h) (Ainf p O),
      ∀ i m, Y i m = F.a (F0 i m) + F.τ * F.a (F1 i m) := by
    choose F0 F1 hF0 using fun i m => F.gen (Y i m)
    exact ⟨F0, F1, hF0⟩
  obtain ⟨G0, G1, hG0⟩ : ∃ G0 G1 : Matrix (Fin d ⊕ Fin k) (Fin h) (Ainf p O),
      ∀ i m, Gm m i = F.a (G0 i m) + F.τ * F.a (G1 i m) := by
    choose G0 G1 hG0 using fun (i : Fin d ⊕ Fin k) (m : Fin h) => F.gen (Gm m i)
    exact ⟨G0, G1, hG0⟩
  have hYF : ∀ i m, F.τ ∣ Y i m - F.a (F0 i m) := fun i m => ⟨F.a (F1 i m), by rw [hF0 i m]; ring⟩
  have hGG : ∀ i m, F.τ ∣ Gm m i - F.a (G0 i m) := fun i m => ⟨F.a (G1 i m), by rw [hG0 i m]; ring⟩
  have hθY : ∀ i m, WittVector.fontaineTheta O p (F0 i m) = F.θ (Y i m) := by
    intro i m; rw [hF0 i m, map_add, map_mul, hθτ, zero_mul, add_zero, F.θ_a]
  have hθG : ∀ i m, WittVector.fontaineTheta O p (G0 i m) = F.θ (Gm m i) := by
    intro i m; rw [hG0 i m, map_add, map_mul, hθτ, zero_mul, add_zero, F.θ_a]
  have hdvdμ : ∀ x : Ainf p O, Sandwich.mu ε ∣ x → F.τ ∣ F.a x := by
    rintro x ⟨c, rfl⟩; rw [map_mul, ← F.p_τ]; exact ⟨p * F.a c, by ring⟩
  have hone : ∀ i j, F.τ ∣ (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B) i j -
      F.a ((1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)) i j) := by
    intro i j; simp only [Matrix.one_apply]; split_ifs <;> simp
  have hpone : ∀ i j, F.τ ∣ ((p : F.B) • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B)) i j -
      F.a (((p : Ainf p O) • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O))) i j) := by
    intro i j; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
  have hel : ∀ (x : F.B) (y : Ainf p O), F.a y = x → ∀ i : Fin d ⊕ Fin k,
      F.a (Sum.elim (fun _ => y) (fun _ => (1 : Ainf p O)) i) = Sum.elim (fun _ => x) (fun _ => 1) i := by
    intro x y hxy i; rcases i with i | i <;> simp [hxy]
  have hL : ∀ i j, F.τ ∣ (blk d k (p : F.B) 1 * U.transpose) i j -
      F.a ((blk d k (p : Ainf p O) 1 * V.transpose) i j) := by
    intro i j
    simp only [blk, Matrix.diagonal_mul, Matrix.transpose_apply, map_mul]
    rw [hel (p : F.B) (p : Ainf p O) (map_natCast _ _) i, ← mul_sub]
    exact dvd_mul_of_dvd_right (hUV j i) _
  have hR : ∀ i j, F.τ ∣ (U * blk d k (p : F.B) 1) i j -
      F.a ((V * blk d k (p : Ainf p O) 1) i j) := by
    intro i j
    simp only [blk, Matrix.mul_diagonal, map_mul]
    rw [hel (p : F.B) (p : Ainf p O) (map_natCast _ _) j, ← sub_mul]
    exact dvd_mul_of_dvd_left (hUV i j) _

  have hF0μ : ∀ i m, Sandwich.mu ε ∣ (F0.map
      WittVector.frobenius - blk d k (p : Ainf p O) 1 * V.transpose * F0) i m := by
    have := c_modtau p C v O hv ε hε F _ (Fin h) 1 (blk d k (p : F.B) 1 * U.transpose) 1
      (blk d k (p : Ainf p O) 1 * V.transpose) Y F0 hone hL hYF (by rw [Matrix.one_mul, hY])
    simpa only [Matrix.one_mul] using this
  have hdivF := c_divF p C v O hv ε hε F d k h V F0 hV hF0μ (fun i m => by rw [hθY]; exact hYθ i m)
  have hnilF := c_nilF p C v O hv ε hε F d k U V hU hV hUV hN2
  choose Fw hFw1 hFw2 using fun m : Fin h => c_solve p C v O hv ε hε _
    (V.transpose⁻¹ * blk d k 1 (WittVector.frobenius (xi ε))) (fun i => F0 i m) hnilF
    (fun i => hdivF i m)

  set ξ' := WittVector.frobenius (xi ε) with hξ'
  let Fa : Matrix (Fin d ⊕ Fin k) (Fin h) (Ainf p O) := Matrix.of fun i m => Fw m i
  have hFaeq : ξ' • Fa = (V.transpose⁻¹ * blk d k 1 ξ') * Fa.map WittVector.frobenius := by
    exact Matrix.ext fun i m => hFw2 m i
  have hdetV : IsUnit V.transpose.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hφFa : Fa.map WittVector.frobenius = blk d k ξ' 1 * V.transpose * Fa := by
    have e1 : V.transpose * (ξ' • Fa) = blk d k 1 ξ' * Fa.map WittVector.frobenius := by
      rw [hFaeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetV,
        Matrix.one_mul]
    have e2 : ξ' • (blk d k ξ' 1 * V.transpose * Fa) = ξ' • Fa.map WittVector.frobenius := by
      rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_smul, e1, ← Matrix.mul_assoc, blk_mul_blk, mul_one,
        one_mul, blk_same, Matrix.smul_mul, Matrix.one_mul]
    refine Matrix.ext fun i m => ?_
    have := congr_fun (congr_fun e2 i) m
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact (mul_left_cancel₀ hξ0 this).symm
  let Ψ := (blk d k ξ' 1 * V.transpose).map (phiInv p O)
  let Ψ' := (V.transpose⁻¹ * blk d k 1 ξ').map (phiInv p O)
  have hfinj : ∀ x y : Ainf p O, WittVector.frobenius x = WittVector.frobenius y → x = y :=
    fun x y hxy => by rw [← phiInv_frob x, hxy, phiInv_frob]
  have hFaΨ : Fa = Ψ * Fa.map (phiInv p O) := by
    have : (Ψ * Fa.map (phiInv p O)).map WittVector.frobenius = Fa.map WittVector.frobenius := by
      rw [Matrix.map_mul, hφFa, Matrix.map_map, Matrix.map_map]
      have h1 : (WittVector.frobenius ∘ phiInv p O) = id := funext frob_phiInv
      rw [h1, Matrix.map_id, Matrix.map_id]
    refine Matrix.ext fun i m => ?_
    exact (hfinj _ _ (congr_fun (congr_fun this i) m)).symm
  have hΨΨ' : Ψ * Ψ' = xi ε • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)) := by
    have e : blk d k ξ' 1 * V.transpose * (V.transpose⁻¹ * blk d k 1 ξ') =
        ξ' • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.transpose, Matrix.mul_nonsing_inv _ hdetV,
        Matrix.one_mul, blk_mul_blk, mul_one, one_mul, blk_same]
    rw [← Matrix.map_mul, e]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [hξ', phiInv_frob]

  have hG0μ : ∀ i m, Sandwich.mu ε ∣ (V * blk d k (p : Ainf p O) 1 * G0.map WittVector.frobenius -
      (p : Ainf p O) • G0) i m := by
    have := c_modtau p C v O hv ε hε F _ (Fin h) (U * blk d k (p : F.B) 1)
      ((p : F.B) • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B)) (V * blk d k (p : Ainf p O) 1)
      ((p : Ainf p O) • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O))) Gm.transpose G0
      hR hpone (fun i m => hGG i m) (by rw [hG, Matrix.smul_mul, Matrix.one_mul])
    simpa only [Matrix.smul_mul, Matrix.one_mul] using this
  have hdivG := c_divG p C v O hv ε hε F d k h V G0 hG0μ (fun j m => by rw [hθG]; exact hGθ m j)
  have hnilG := c_nilG p C v O hv ε hε F d k U V hUV hN1
  choose Gw hGw1 hGw2 using fun m : Fin h => c_solve p C v O hv ε hε _
    (V * blk d k ξ' 1) (fun i => G0 i m) hnilG (fun i => hdivG i m)
  let Ga : Matrix (Fin h) (Fin d ⊕ Fin k) (Ainf p O) := Matrix.of fun m i => Gw m i
  have hGaeq : ξ' • Ga.transpose = V * blk d k ξ' 1 * Ga.transpose.map WittVector.frobenius :=
    Matrix.ext fun i m => hGw2 m i
  have hφP : (Ga * Fa).map WittVector.frobenius = ξ' • (Ga * Fa) := by
    have e : ξ' • Ga = Ga.map WittVector.frobenius * blk d k ξ' 1 * V.transpose := by
      have := congrArg Matrix.transpose hGaeq
      rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_mul, blk_transpose, Matrix.transpose_map, Matrix.transpose_transpose,
        ← Matrix.mul_assoc] at this
      exact this
    rw [Matrix.map_mul, hφFa, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e, Matrix.smul_mul]

  obtain ⟨u, hu, hτu, hau⟩ := GlobalTheory.T.frobenius_xi_eq_p_mul_unit p C v O hv ε hε F
  obtain ⟨l, hτl, hσl⟩ := GlobalTheory.T.exists_ainf_frame_lift_twisted_frobenius p C v O hv ε hε F u hτu
  let U' := V.map F.a * blk d k u 1
  have hU' : IsUnit U' := by
    refine IsUnit.mul ?_ ?_
    · exact hV.map (RingHom.mapMatrix F.a)
    · refine Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)
      rcases i with i | i
      · exact hu
      · exact isUnit_one
  have hUU' : ∀ i j, F.τ ∣ U i j - U' i j := by
    intro i j
    simp only [U', blk, Matrix.mul_diagonal, Matrix.map_apply]
    rcases j with j | j
    · have : U i (Sum.inl j) - F.a (V i (Sum.inl j)) * u =
          (U i (Sum.inl j) - F.a (V i (Sum.inl j))) - F.a (V i (Sum.inl j)) * (u - 1) := by ring
      simp only [Sum.elim_inl]
      rw [this]
      exact dvd_sub (hUV _ _) (dvd_mul_of_dvd_right hτu _)
    · simp only [Sum.elim_inr, mul_one]
      exact hUV _ _
  obtain ⟨X, hX1, hX2⟩ := GlobalTheory.T.isIso_windows_of_matrix_congr_mod_tau p C v O hv ε hε F d k U U' hU hU' hUU' hN1
  obtain ⟨hn1', hn2'⟩ := c_nilCong p C v O hv ε hε F d k U U' hU hU' hUU' hN2 hN1
  have haξ : F.a ξ' = (p : F.B) * u := hau
  let Z := Fa.map F.a
  have hZσ : Z.map F.σ = blk d k (p : F.B) 1 * U'.transpose * Z := by
    have e1 : Z.map F.σ = (Fa.map WittVector.frobenius).map F.a :=
      Matrix.ext fun i m => F.σ_a _
    rw [e1, hφFa, Matrix.map_mul, Matrix.map_mul, blk_map, haξ, map_one, Matrix.transpose_map]
    show _ = blk d k (p : F.B) 1 * (V.map F.a * blk d k u 1).transpose * Fa.map F.a
    rw [Matrix.transpose_mul, blk_transpose, ← Matrix.mul_assoc (blk d k (p : F.B) 1), blk_mul_blk,
      mul_one]
  have hZY : ∀ i m, F.τ ∣ Z i m - Y i m := by
    intro i m
    have e : Z i m - Y i m = F.a (Fw m i - F0 i m) - (Y i m - F.a (F0 i m)) := by
      simp only [Z, Fa, Matrix.map_apply, Matrix.of_apply, map_sub]; ring
    rw [e]
    exact dvd_sub (hdvdμ _ (hFw1 m i)) (hYF i m)
  have hZ := c_cmpF p C v O hv ε hε F d k h U U' X Y Z hU' hn1' hn2' hX2 hX1 hY hZσ hZY
  let W := Ga.transpose.map F.a
  have hWσ : U' * blk d k (p : F.B) 1 * W.map F.σ = ((p : F.B) * u) • W := by
    have e1 : W.map F.σ = (Ga.transpose.map WittVector.frobenius).map F.a :=
      Matrix.ext fun i m => F.σ_a _
    have hGaeq' : blk d k ξ' ξ' * Ga.transpose = V * blk d k ξ' 1 * Ga.transpose.map WittVector.frobenius := by
      rw [blk_same, Matrix.smul_mul, Matrix.one_mul]; exact hGaeq
    have e2 := congrArg (fun M => M.map F.a) hGaeq'
    simp only [Matrix.map_mul, blk_map, haξ, map_one] at e2
    have e3 : U' * blk d k (p : F.B) 1 = V.map F.a * blk d k ((p : F.B) * u) 1 := by
      show V.map F.a * blk d k u 1 * blk d k (p : F.B) 1 = _
      rw [Matrix.mul_assoc, blk_mul_blk, mul_comm u, mul_one]
    rw [e1, e3, ← e2, blk_same, Matrix.smul_mul, Matrix.one_mul]

  have hWG : ∀ i m, F.τ ∣ W i m - Gm m i := by
    intro i m
    have e : W i m - Gm m i = F.a (Gw m i - G0 i m) - (Gm m i - F.a (G0 i m)) := by
      simp only [W, Ga, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_sub]; ring
    rw [e]
    exact dvd_sub (hdvdμ _ (hGw1 m i)) (hGG i m)
  have hXW := c_cmpG p C v O hv ε hε F d k h U U' X u l Gm W hU hN2 hN1 hτu hX2 hX1 hσl hτl hG hWσ hWG
  have hlμ : l * F.a (Sandwich.mu ε) = F.a (Sandwich.mu ε) := by
    obtain ⟨c, hc⟩ := hτl
    rw [← F.p_τ, sub_eq_iff_eq_add.1 hc]
    linear_combination (p * c) * F.τ_sq
  have hprod : (Ga * Fa).map F.a = F.a (Sandwich.mu ε) •
      (1 : Matrix (Fin h) (Fin h) F.B) := by
    have eW : Ga.map F.a = W.transpose := by
      simp only [W, Matrix.transpose_map, Matrix.transpose_transpose]
    rw [Matrix.map_mul, eW, show Fa.map F.a = Z from rfl, hZ, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, hXW, Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.smul_mul, hGY, smul_smul, hlμ]
  have hGaFa : Ga * Fa = Sandwich.mu ε • (1 : Matrix (Fin h) (Fin h) (Ainf p O)) := by
    refine Matrix.ext fun i j => ?_
    refine c_eig p C v O hv ε hε F _ _ ?_ ?_ ?_
    · have := congr_fun (congr_fun hφP i) j
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using this
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_one, mul_zero, map_zero, frob_mu]
    · have := congr_fun (congr_fun hprod i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this ⊢
      rw [this]
      split_ifs <;> simp
  refine ⟨Fa, Ga, Ψ, Ψ', hGaFa, hFaΨ, hΨΨ', fun i m => ?_, fun m i => ?_⟩
  · obtain ⟨c, hc⟩ := hFw1 m i
    show WittVector.fontaineTheta O p (Fw m i) = _
    rw [sub_eq_iff_eq_add.1 hc, map_add, map_mul, theta_mu hv hε, zero_mul, zero_add, hθY]
  · obtain ⟨c, hc⟩ := hGw1 m i
    show WittVector.fontaineTheta O p (Gw m i) = _
    rw [sub_eq_iff_eq_add.1 hc, map_add, map_mul, theta_mu hv hε, zero_mul, zero_add, hθG]
end GlobalTheory.WinLift.Top
