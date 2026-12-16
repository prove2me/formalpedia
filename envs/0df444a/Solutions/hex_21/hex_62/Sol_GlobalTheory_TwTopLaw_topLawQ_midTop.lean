-- Prove2me | solution 1 for GlobalTheory.TwTopLaw.topLawQ_midTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:34.063891+00:00
-- url     : https://prove2.me/submissions/0ba417df-a7d2-4a95-9391-6f11c25ac46e

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevels
import Theorems.hex_fd.hex_ce.Thm_GlobalTheory_TwTopLaw_xiZ_br_inv
import Theorems.hex_46.hex_13.Thm_GlobalTheory_TwTopLaw_fin_alg
import Theorems.hex_ca.hex_d3.Thm_GlobalTheory_TwTopLaw_det_eq_of_blk
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_5a.hex_40.Thm_Formalism_L2_Col_tlq_inX_zero
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_eb.hex_43.Thm_Formalism_L2_Ker_cOf_topB
import Theorems.hex_25.hex_e7.Thm_Formalism_L2_Ker_ftY_moveQ
import Theorems.hex_eb.hex_86.Thm_Formalism_L2_Ker_glint_int
import Theorems.hex_ae.hex_e4.Thm_Formalism_L2_Ker_jq_LLz
import Theorems.hex_61.hex_81.Thm_Formalism_L2_Ker_kj_midQ
import Theorems.hex_d4.hex_65.Thm_Formalism_L2_Ker_lamQB_eq
import Theorems.hex_8a.hex_36.Thm_Formalism_L2_Ker_phiQ_law
import Theorems.hex_78.hex_8c.Thm_Formalism_L2_Ker_qOf_memB
import Theorems.hex_84.hex_b5.Thm_Formalism_L2_Ker_rank_midQ
import Theorems.hex_a4.hex_cb.Thm_Formalism_L2_Ker_redMQ_mul_inv
import Theorems.hex_3f.hex_24.Thm_Formalism_L2_Ker_redP_detEquiv
import Theorems.hex_31.hex_ce.Thm_Formalism_L2_Ker_redV_map
import Theorems.hex_e4.hex_79.Thm_Formalism_L2_Ker_scal_law
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_7c.hex_01.Thm_Formalism_MainNotions_G_CmpJ_scaleE_apply
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_10.hex_1c.Thm_Formalism_MainNotions_J_hs2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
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
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.G.CmpJ.scaleE_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTopLaw
open Matrix
set_option maxHeartbeats 4000000
namespace GlobalTheory.TwTopLaw
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) {G : ChGlob X R.m} {m2 : ℕ},
  ChIdx.Ok Ch sel mu cst L G m2 → QUnif sel mu → ∀ (b : L.β (m2 + 1)) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
  ∀ (g : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))) (z : X.K), MidLev Ch sel mu cst (m2 + 1) P (L.h (m2 + 1) b P) g z →
  ∀ (g' : Sp X.E (R.N (m2 + 1 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1))) (z' : X.K), TopLev Ch sel mu cst (m2 + 1 + 1) P g' z' →
  ∀ (y : HomE X.E (R.N (m2 + 1)) (R.N (m2 + 1 + 1))) (y₁ y₂ : Sp X.E (R.N (m2 + 1))),
  ((qOf P.1 : X.E) ^ cst.M)⁻¹ • (y₁ - y₂) ∈ stdAt X.E (R.N (m2 + 1)) P.1 →
  ((qOf P.1 : X.E) ^ cst.M) • y₂ ∈ stdAt X.E (R.N (m2 + 1)) P.1 →
  z' * topDat Ch sel mu cst (m2 + 1) P (g'.symm.toLinearMap ∘ₗ y ∘ₗ g.toLinearMap) (g.symm y₁) *
      rhoS Ch sel mu (m2 + 1) P ((LinearEquiv.det g : X.Eˣ) : X.E) * rhoT Ch sel mu (m2 + 1) P ((LinearEquiv.det g' : X.Eˣ) : X.E) =
    z * topDat Ch sel mu cst (m2 + 1) P y y₂ := by
  intro X Pr R Ch sel S mu cst L G m2 hOk hU b P hP g z hmid g' z' htop y y₁ y₂ hδ hq
  classical
  have hm := hOk.hm
  have hcst := hOk.cst_ok
  have hD := hOk.depthQ P hP
  have hwQ : P.1 ∈ QE sel (mu : Chr X.F X.E X.K) := (Finset.mem_union.mp P.2).resolve_left hP
  have hqm : ((qOf P.1 : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := qOf_memB P.1
  have hu := hU P.1 hwQ
  have hq0 := ciQ_ne_zero hu
  have hNpos := R.N_pos (m2 + 1 + 1)
  have hNm : R.N (m2 + 1 + 1) = R.N R.m := by rw [hm]
  have hn' : R.N (m2 + 1) = R.r + (m2 + 1) * R.t := rank_midQ (R := R) hm
  have hr' : R.r ≤ R.N (m2 + 1) := by rw [hn']; exact Nat.le_add_right _ _
  have hnA : R.N (m2 + 1 + 1) - 1 + 0 = R.r + R.m * R.t := by rw [hNm, Nat.add_zero]; exact rank_X'_eq R
  have hrA : R.r ≤ R.N (m2 + 1 + 1) - 1 + 0 := by rw [hnA]; exact Nat.le_add_right _ _
  have hc0 : cOf R (m2 + 1) = 0 := cOf_topB hm
  have hkj := kj_midQ (R := R) hm
  set ξ := resChar (mu : Chr X.F X.E X.K) P.1 with hξ

  have hgC : g ∈ prCat (Pr := Pr) cst.sharp (m2 + 1) P.1 (L.h (m2 + 1) b P) :=
    (exists_midLev_iff Ch sel mu cst (m2 + 1) P (L.h (m2 + 1) b P) g).1 ⟨z, hmid⟩
  have hgI : g ∈ GLint X.E (R.N (m2 + 1)) P.1 := hOk.int (m2 + 1) b P hgC
  have hgiI : g⁻¹ ∈ GLint X.E (R.N (m2 + 1)) P.1 := (GLint X.E (R.N (m2 + 1)) P.1).inv_mem hgI
  have hJ : ∀ rr : AutY X R (m2 + 1), rr ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (m2 + 1) P.1) (L.h (m2 + 1) b P) →
      rr ∈ LocE.JQ P.1 (qOf P.1) (R.k + (m2 + 1)) (R.N (m2 + 1)) (cOf R (m2 + 1)) := by
    intro rr hrr
    have h2 := hrr.2
    rw [hOk.last_h] at h2
    have h3 : rr ∈ Jat (Pr := Pr) (R := R) cst.sharp (m2 + 1) P.1 := by simpa [MulAut.conj_apply] using h2
    unfold Jat at h3
    rwa [if_neg hP] at h3
  obtain ⟨rc, hrc, hxc, rfl⟩ := hmid
  have hgiC : g⁻¹ ∈ prCat (Pr := Pr) cst.sharp (m2 + 1) P.1 (L.h (m2 + 1) b P) := Subgroup.inv_mem _ hgC
  unfold prCat at hgiC
  obtain ⟨ri, hri, hxi⟩ := hgiC
  have lB : LLz R.r (redMQ P.1 g.toLinearMap) := by
    have := jq_LLz hqm hq0 (hJ rc hrc) hxc
    rwa [hkj] at this
  have lC : LLz R.r (redMQ P.1 (g⁻¹ : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))).toLinearMap) := by
    have := jq_LLz hqm hq0 (hJ ri hri) hxi
    rwa [hkj] at this

  obtain ⟨j, hj, hpr, hat, rfl⟩ := htop
  unfold rowLevTop at hj
  rw [if_neg hP] at hj
  have hjI : j ∈ GLint X.E (R.N (m2 + 1 + 1) - 1 + 0) P.1 := hj.1
  have hjiI : j⁻¹ ∈ GLint X.E (R.N (m2 + 1 + 1) - 1 + 0) P.1 := (GLint X.E _ P.1).inv_mem hjI
  have hji : j⁻¹ ∈ LocE.JQ P.1 (qOf P.1) R.r (R.N (m2 + 1 + 1) - 1) 0 := Subgroup.inv_mem _ hj
  have lAi : LLz R.r (redMQ P.1 j.toLinearMap) :=
    jq_LLz (n := R.N (m2 + 1 + 1) - 1) (c := 0) (g := j) (rr := j) hqm hq0 hj (fun x => by rw [tlq_inX_zero, tlq_inX_zero])
  have lA : LLz R.r (redMQ P.1 (j⁻¹ : Sp X.E (R.N (m2 + 1 + 1) - 1 + 0) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1) - 1 + 0)).toLinearMap) :=
    jq_LLz (n := R.N (m2 + 1 + 1) - 1) (c := 0) (g := j⁻¹) (rr := j⁻¹) hqm hq0 hji (fun x => by rw [tlq_inX_zero, tlq_inX_zero])

  have hpr' : ∀ v, prXpG X.E (R.N (m2 + 1 + 1)) (g'.symm v) = j⁻¹ (prXpG X.E (R.N (m2 + 1 + 1)) v) := by
    intro v
    have := LinearMap.congr_fun hpr (g'.symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [this]
    show _ = j.symm (j _)
    rw [LinearEquiv.symm_apply_apply]
  have hat' : ∀ v, atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) (g'.symm v) = atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) v := by
    intro v
    have := LinearMap.congr_fun hat (g'.symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have eX : prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ (g'.symm.toLinearMap ∘ₗ y ∘ₗ g.toLinearMap) ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))) =
      (j⁻¹ : Sp X.E (R.N (m2 + 1 + 1) - 1 + 0) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1) - 1 + 0)).toLinearMap ∘ₗ (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y) ∘ₗ
        g.toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))) := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact hpr' _
  have eT : atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) ∘ₗ (g'.symm.toLinearMap ∘ₗ y ∘ₗ g.toLinearMap) =
      (atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) ∘ₗ y) ∘ₗ ((⟨g, hgI⟩ : ↥(GLint X.E (R.N (m2 + 1)) P.1)) : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))).toLinearMap := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact hat' _
  have hδ' : ((qOf P.1 : X.E) ^ cst.M)⁻¹ • ((⟨g, hgI⟩ : ↥(GLint X.E (R.N (m2 + 1)) P.1)).1 (g.symm y₁) - y₂) ∈ stdAt X.E (R.N (m2 + 1)) P.1 := by
    show ((qOf P.1 : X.E) ^ cst.M)⁻¹ • (g (g.symm y₁) - y₂) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact hδ
  have hft := ftY_moveQ sel mu cst hcst P hP hD ⟨g, hgI⟩ (atNL X.E (R.N (m2 + 1 + 1)) (R.N (m2 + 1 + 1) - 1) ∘ₗ y) y₂ (g.symm y₁) hδ' hq
  have h1 : redMQ P.1 j.toLinearMap * redMQ P.1 (j⁻¹ : Sp X.E (R.N (m2 + 1 + 1) - 1 + 0) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1) - 1 + 0)).toLinearMap = 1 := by
    have := redMQ_mul_inv P.1 hjiI
    rwa [inv_inv] at this
  have h2 : redMQ P.1 g.toLinearMap * redMQ P.1 (g⁻¹ : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))).toLinearMap = 1 := by
    have := redMQ_mul_inv P.1 hgiI
    rwa [inv_inv] at this
  have hphi : PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) P.1
      ((j⁻¹ : Sp X.E (R.N (m2 + 1 + 1) - 1 + 0) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1) - 1 + 0)).toLinearMap ∘ₗ (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y) ∘ₗ
        g.toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) =
      xiZ ξ ((redMQ P.1 (j⁻¹ : Sp X.E (R.N (m2 + 1 + 1) - 1 + 0) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1) - 1 + 0)).toLinearMap).submatrix (Fin.castLE hrA) (Fin.castLE hrA)).det *
        xiZ ξ ((redMQ P.1 g.toLinearMap).submatrix (Fin.castLE hr') (Fin.castLE hr')).det *
        PhiTopG Ch mu cst.sharp (m2 + 1) (m2 + 1 + 1) (R.N (m2 + 1 + 1)) P.1
          (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) := by
    unfold PhiTopG
    rw [if_neg hP]
    exact phiQ_law hqm hu ξ R.k R.r (cOf R (m2 + 1)) (R.N (m2 + 1)) (R.N (m2 + 1 + 1) - 1) hc0 hr' hrA hgI hjiI _ _ _
      (fun v hv => redV_map P.1 _ (glint_int P.1 hjiI) hv) lA lAi lB lC h1 h2 (prXpG X.E (R.N (m2 + 1 + 1)) ∘ₗ y)

  have hs1 : rhoS Ch sel mu (m2 + 1) P ((LinearEquiv.det g : X.Eˣ) : X.E) = xiZ ξ⁻¹ (redMQ P.1 g.toLinearMap).det := by
    unfold rhoS
    rw [if_neg hP, unitV_eq, redP_detEquiv P.1 hgI]
  have hdet : ((LinearEquiv.det g' : X.Eˣ) : X.E) = ((LinearEquiv.det j : X.Eˣ) : X.E) :=
    det_eq_of_blk (by omega) g' j hpr hat
  have hs2 : rhoT Ch sel mu (m2 + 1) P ((LinearEquiv.det g' : X.Eˣ) : X.E) = xiZ ξ (redMQ P.1 j.toLinearMap).det := by
    unfold rhoT
    rw [if_neg hP, unitV_eq, hdet, redP_detEquiv P.1 hjI]
  have hz' : rowChrTop Ch mu cst.sharp (m2 + 1 + 1) (R.N (m2 + 1 + 1)) P.1 j.toLinearMap =
      (xiZ ξ ((redMQ P.1 j.toLinearMap).submatrix (brI hnA) (brI hnA)).det)⁻¹ := by
    unfold rowChrTop
    rw [if_neg hP]
    exact lamQB_eq ξ (kj := R.r) (r := R.r) (n := R.N (m2 + 1 + 1) - 1 + 0) (c := 0) (d := R.m * R.t) rfl hnA hjI (rr := j)
      (fun x => by rw [tlq_inX_zero, tlq_inX_zero])
  have hz : chiInv Ch sel mu cst (m2 + 1) P (L.h (m2 + 1) b P) rc =
      (xiZ ξ ((redMQ P.1 g.toLinearMap).submatrix (brI hn') (brI hn')).det)⁻¹ := by
    unfold chiInv
    rw [hOk.last_h]
    have hrange : Finset.range (cOf R (m2 + 1) - 1) = ∅ := by
      rw [cOf_topB hm]
      rfl
    have hn1 : Loc.n1Arg rc = 0 := by
      unfold Loc.n1Arg
      rw [hrange, Finset.sum_empty]
    have hone : ((1 : AutY X R (m2 + 1))⁻¹ * rc * 1 : AutY X R (m2 + 1)) = rc := by simp
    rw [hn1, hcst.psi_int _ 0 ciIntAt_zero, inv_one, one_mul, hone]
    unfold lamRow
    rw [if_neg hP, lamQB_eq _ hkj hn' hgI hxc]
  have hS := scal_law ξ hnA hn' hrA hr' (redMQ P.1 (j⁻¹ : Sp X.E (R.N (m2 + 1 + 1) - 1 + 0) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1 + 1) - 1 + 0)).toLinearMap)
    (redMQ P.1 j.toLinearMap) (redMQ P.1 g.toLinearMap) (redMQ P.1 (g⁻¹ : Sp X.E (R.N (m2 + 1)) ≃ₗ[X.E] Sp X.E (R.N (m2 + 1))).toLinearMap) lA lC h1 h2
  have k1 := xiZ_br_inv ξ hnA _ _ lA (redMQ_mul_inv P.1 hjI)
  have k2 := xiZ_br_inv ξ hn' _ _ lC (redMQ_mul_inv P.1 hgI)
  unfold topDat
  rw [eX, hphi, hz', hz, hs1, hs2, eT, hft]
  exact fin_alg _ _ _ _ _ _ _ _ _ _ hS k1 k2
end GlobalTheory.TwTopLaw
