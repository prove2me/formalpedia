-- Prove2me | solution 1 for GlobalTheory.lastStepDatumLaw_K1Depth_twiceM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:50.629124+00:00
-- url     : https://prove2.me/submissions/e4aa6443-96a7-43f0-b6e6-6e6243d244d2

import Mathlib
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d8.hex_eb.Def_Formalism_LocalToGlobal_Columns_XtSumSingle
import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_40.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiTop
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Theorems.hex_c0.hex_dc.Thm_GlobalTheory_ftY_pert_qM
import Theorems.hex_0e.hex_e2.Thm_GlobalTheory_residueClassProduct_invariant_K1Depth_twiceM
import Theorems.hex_16.hex_b0.Thm_GlobalTheory_redMQ_idEquiv
import Theorems.hex_77.hex_56.Thm_P2M_GlobalTheory_xiZ_one__9dae9e84cac5
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_fc.hex_fc.Thm_Formalism_L2_Col_ctl_lift
import Theorems.hex_e5.hex_2b.Thm_Formalism_L2_Col_isKOneType_of_mem_kOne
import Theorems.hex_e7.hex_d0.Thm_Formalism_L2_Col_isKOneType_symm_of_mem_kOne
import Theorems.hex_73.hex_59.Thm_Formalism_L2_Col_kOneType_block_matrix
import Theorems.hex_5a.hex_40.Thm_Formalism_L2_Col_tlq_inX_zero
import Theorems.hex_2b.hex_86.Thm_Formalism_L2_Col_tlq_phiQ_red
import Theorems.hex_aa.hex_69.Thm_Formalism_L2_Col_tlq_phiQ_supp
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_eb.hex_43.Thm_Formalism_L2_Ker_cOf_topB
import Theorems.hex_ae.hex_e4.Thm_Formalism_L2_Ker_jq_LLz
import Theorems.hex_d4.hex_65.Thm_Formalism_L2_Ker_lamQB_eq
import Theorems.hex_8a.hex_36.Thm_Formalism_L2_Ker_phiQ_law
import Theorems.hex_78.hex_8c.Thm_Formalism_L2_Ker_qOf_memB
import Theorems.hex_84.hex_b5.Thm_Formalism_L2_Ker_rank_midQ
import Theorems.hex_3f.hex_24.Thm_Formalism_L2_Ker_redP_detEquiv
import Theorems.hex_e4.hex_79.Thm_Formalism_L2_Ker_scal_law
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker NumberField IsDedekindDomain Classical
noncomputable section
open GlobalTheory
open Module Matrix
set_option maxHeartbeats 4000000
namespace GlobalTheory
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {m2 : ℕ} (w : rowSG Pr sel mu) (hw : w.1 ∉ Pr.vGs) (κ' : ↥(GLint X.E (R.N (m2 + 1 + 1)) w.1)) (hc' : κ'⁻¹ ∈ (twTt (R := R) sel mu (m2 + 1 + 1) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩).H) (y : HomE X.E (R.N (m2 + 1)) (R.N (m2 + 1 + 1))) (y₁ : Sp X.E (R.N (m2 + 1))), R.m = m2 + 2 → cst.Ok → ((qOf w.1 : ℕ) : 𝓞 X.E) ∉ w.1.asIdeal ^ 2 → 2 * cst.M ≤ cst.D w → 2 * cst.M ≤ twTopDepth R → ((qOf w.1 : X.E) ^ cst.M) • y₁ ∈ stdAt X.E (R.N (m2 + 1)) w.1 → rhoT Ch sel mu (m2 + 1) w (LinearEquiv.det κ'.1 : X.Eˣ) * topDat Ch sel mu cst (m2 + 1) w (κ'.1.symm.toLinearMap ∘ₗ y) y₁ = (((twTt (R := R) sel mu (m2 + 1 + 1) ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩).lam ⟨κ'⁻¹, hc'⟩ : X.Kˣ) : X.K) * topDat Ch sel mu cst (m2 + 1) w y y₁ := by
  intro X Pr R Ch sel S mu cst m2 w hw κ' hc' y y₁ hm hcst hu hD2 hMc hq1
  have hwQ : w.1 ∈ QE sel (mu : Chr X.F X.E X.K) := (Finset.mem_union.mp w.2).resolve_left hw
  have hqm : ((qOf w.1 : ℕ) : 𝓞 X.E) ∈ w.1.asIdeal := qOf_memB w.1
  have hq0 := ciQ_ne_zero hu
  have hM1 : 1 ≤ cst.M := hcst.M_pos
  have hcc : 1 ≤ twTopDepth R := by unfold twTopDepth; omega
  have hNpos := R.N_pos (m2 + 1 + 1)
  have hN : R.N (m2 + 1 + 1) = (R.N (m2 + 1 + 1) - 1) + 1 := by omega
  have hNm : R.N (m2 + 1 + 1) = R.N R.m := by rw [hm]
  have hn' : R.N (m2 + 1) = R.r + (m2 + 1) * R.t := rank_midQ (R := R) hm
  have hr' : R.r ≤ R.N (m2 + 1) := by rw [hn']; exact Nat.le_add_right _ _
  have hnA : R.N (m2 + 1 + 1) - 1 + 0 = R.r + R.m * R.t := by rw [hNm, Nat.add_zero]; exact rank_X'_eq R
  have hrA : R.r ≤ R.N (m2 + 1 + 1) - 1 + 0 := by rw [hnA]; exact Nat.le_add_right _ _
  have hc0 : cOf R (m2 + 1) = 0 := cOf_topB hm
  set ξ := resChar (mu : Chr X.F X.E X.K) w.1 with hξ
  let g : ↥(GLint X.E (R.N (m2 + 1 + 1)) w.1) := κ'⁻¹
  have hK : IsKOneType w.1 (qOf w.1) (twTopDepth R) (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))) := isKOneType_of_mem_kOne w.1 g hc'
  have hK' : IsKOneType w.1 (qOf w.1) (twTopDepth R) (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).symm :=
    isKOneType_symm_of_mem_kOne w.1 g hc'
  obtain ⟨⟨hAA, hAA'⟩, ⟨-, hdetAi⟩, hD⟩ := kOneType_block_matrix hqm hq0 hN hcc _ hK hK'
  set A : Matrix (Fin (R.N (m2 + 1 + 1) - 1 + 0)) (Fin (R.N (m2 + 1 + 1) - 1 + 0)) (𝓞 X.E ⧸ w.1.asIdeal) :=
    Matrix.of fun i j => redP w.1 ((g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))) (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)
    with hAdef
  set Ai : Matrix (Fin (R.N (m2 + 1 + 1) - 1 + 0)) (Fin (R.N (m2 + 1 + 1) - 1 + 0)) (𝓞 X.E ⧸ w.1.asIdeal) :=
    Matrix.of fun i j => redP w.1 ((g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).symm (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)
    with hAidef
  let AG : GL (Fin (R.N (m2 + 1 + 1) - 1 + 0)) (𝓞 X.E ⧸ w.1.asIdeal) := ⟨A, Ai, hAA', hAA⟩
  have hLLz : LLz R.r (redMQ w.1 (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).toLinearMap) :=
    jq_LLz (n := R.N (m2 + 1 + 1)) (c := 0) (g := (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))))
      (rr := (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1)))) hqm hq0 hc'.1 (fun x => by rw [tlq_inX_zero, tlq_inX_zero])
  have hLLzi : LLz R.r (redMQ w.1 (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).symm.toLinearMap) :=
    jq_LLz (n := R.N (m2 + 1 + 1)) (c := 0) (g := (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).symm)
      (rr := (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).symm) hqm hq0
      ((twK1H w.1 _ _ _).inv_mem hc').1 (fun x => by rw [tlq_inX_zero, tlq_inX_zero])
  have lA : LLz R.r A := fun i j hi hj => hLLz ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi hj
  have lAi : LLz R.r Ai := fun i j hi hj => hLLzi ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi hj
  obtain ⟨γ, hγI, hγ, -⟩ := ctl_lift (P := w.1) AG
  have hrA' : R.r ≤ R.N (m2 + 1 + 1) - 1 := hrA
  have hs2 : rhoT Ch sel mu (m2 + 1) w (LinearEquiv.det κ'.1 : X.Eˣ) = xiZ ξ Ai.det := by
    unfold rhoT
    rw [if_neg hw, unitV_eq, redP_detEquiv w.1 κ'.2]
    exact congrArg (xiZ ξ) hdetAi
  have hnD : R.N (m2 + 1 + 1) = R.r + (R.m * R.t + 1) := by omega
  have hl1 : (((twTt (R := R) sel mu (m2 + 1 + 1) ⟨w.1, hwQ⟩).lam ⟨κ'⁻¹, hc'⟩ : X.Kˣ) : X.K) =
      (xiZ ξ (A.submatrix (brI hnA) (brI hnA)).det)⁻¹ := by
    show LocE.lamQB ξ R.r (R.N (m2 + 1 + 1)) (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))).toLinearMap = _
    have e := lamQB_eq (P := w.1) ξ (kj := R.r) (r := R.r) (n := R.N (m2 + 1 + 1)) (c := 0) (d := R.m * R.t + 1) rfl hnD g.2
      (rr := (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1)))) (fun x => by rw [tlq_inX_zero, tlq_inX_zero])
    rw [e, hD R.r (R.m * R.t) hnA]

  have hf : (1 : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))) ∈ GLint X.E (R.N (m2 + 1)) w.1 := Subgroup.one_mem _
  have hf1 := redMQ_idEquiv w.1 (R.N (m2 + 1))
  have l1 : LLz R.r (1 : Matrix (Fin (R.N (m2 + 1))) (Fin (R.N (m2 + 1))) (𝓞 X.E ⧸ w.1.asIdeal)) := fun i j hi hj =>
    Matrix.one_apply_ne (fun h => by rw [h] at hi; omega)
  have hcore := residueClassProduct_invariant_K1Depth_twiceM (E := X.E) (K := X.K) (P := w.1) (q := qOf w.1) hqm hq0 (n' := R.N (m2 + 1)) (N := R.N (m2 + 1 + 1))
    (M := cst.M) (cc := twTopDepth R) (by omega) hM1 hMc
    (fun x => PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1 (x ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))))
    (fun x h => by
      unfold PhiTopG at h
      (try rw [if_neg hw] at h)
      exact tlq_phiQ_supp hqm hu ξ hc0 hr' hrA' x h)
    (fun x x' hx hx' hred => by
      show PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1 _ = PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1 _
      unfold PhiTopG
      rw [if_neg hw]
      exact tlq_phiQ_red hqm hu ξ hc0 hr' hrA' x x' hx hx' hred)
    (fun η => ftY sel mu cst w η y₁)
    (fun η h => by
      unfold ftY at h
      rw [if_neg hw] at h
      split_ifs at h with hI
      · exact hI
      · exact absurd rfl h)
    (fun η δ hδ' => ftY_pert_qM sel mu cst hcst w hw hD2 η δ y₁ hδ' hq1)
    (g : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))) hK hK' γ hγI hγ y
  have hphi : PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1
      ((γ.toLinearMap ∘ₗ prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y) ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) =
      xiZ ξ (A.submatrix (Fin.castLE hrA') (Fin.castLE hrA')).det *
        xiZ ξ ((redMQ w.1 (1 : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))).toLinearMap).submatrix (Fin.castLE hr') (Fin.castLE hr')).det *
        PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1
          (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) := by
    unfold PhiTopG
    rw [if_neg hw]
    exact phiQ_law hqm hu ξ R.k R.r (cOf R (m2 + 1)) (R.N (m2 + 1)) (R.N (m2 + 1 + 1) - 1) hc0 hr' hrA' hf hγI A Ai
      1 hγ lA lAi (hf1 ▸ l1) l1 hAA (by rw [hf1, mul_one]) (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y)
  have hS := scal_law ξ hnA hn' hrA hr' A Ai 1 1 lA l1 hAA (mul_one 1)
  have hbrI : Function.Injective (brI (r := R.r) hn') := fun a b h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [brI] at this
    omega)
  rw [Matrix.submatrix_one _ (Fin.castLE_injective hr'), Matrix.submatrix_one _ hbrI] at hS
  simp only [Matrix.det_one, xiZ_one', one_mul, mul_one] at hS
  unfold topDat
  have e1 : PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1
        (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ (κ'.1.symm.toLinearMap ∘ₗ y) ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) *
      ftY sel mu cst w (atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) ∘ₗ (κ'.1.symm.toLinearMap ∘ₗ y)) y₁ =
      PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) w.1
        ((γ.toLinearMap ∘ₗ prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y) ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) *
      ftY sel mu cst w (atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) ∘ₗ y) y₁ :=
    hcore
  rw [e1, hs2, hl1, hphi, hf1, Matrix.submatrix_one _ (Fin.castLE_injective hr'), Matrix.det_one, xiZ_one', mul_one, ← hS]
  ring
end GlobalTheory
