-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.frame_la
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:13:40.164263+00:00
-- url     : https://prove2.me/submissions/de6b4a3e-35e1-4e8f-844d-dcf51db13f07

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
import Theorems.hex_d2.hex_66.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_comb_left
import Theorems.hex_8d.hex_10.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_comb_right
import Theorems.hex_a0.hex_28.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_add_left
import Theorems.hex_f2.hex_2f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_add_right
import Theorems.hex_d2.hex_44.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_swap
import Theorems.hex_47.hex_9d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_adj_last
import Theorems.hex_77.hex_de.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_mulVec_adjCol
import Theorems.hex_64.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_mul_eq_zero_of_last
import Theorems.hex_79.hex_ab.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_quad_last
import Theorems.hex_75.hex_3d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_solM_add
import Theorems.hex_dd.hex_11.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_solM_mulVec
import Theorems.hex_26.hex_0a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_sum_comb
import Theorems.hex_91.hex_b5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_sum_mem_X
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_83.hex_6f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_sum_mem_X
import Theorems.hex_f4.hex_54.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_adj_last
import Theorems.hex_40.hex_49.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_orth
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
attribute [local simp] PI.NRL.coe_cj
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
open scoped Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
theorem _root_.solution {r : ℕ} {T T' : E} (F : FlagG S r T) (f₁ : Fin (r + 1) → S.V)
    (h1 : ∀ a b, (a ≠ Fin.last r ∨ b ≠ Fin.last r) → S.hT (f₁ a) (f₁ b) = 0)
    (h2 : S.hT (f₁ (Fin.last r)) (f₁ (Fin.last r)) = -T')
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hZ : Z.det ≠ 0) (hZ₁ : (gram S f₁ F.fvec).det ≠ 0)
    (hx : leadMinorE (gram S f₁ F.fvec) r * Z.det = leadMinorE Z r * (gram S f₁ F.fvec).det) :
    ∃ F₂ : FlagG S r T', Zhat F F₂ = Z ∧
      Z.det • om S F.fvec f₁ - (gram S f₁ F.fvec).det • om S F.fvec F₂.fvec ∈ F.X ∧
      ∀ b, F₂.fvec b ∈ Submodule.span E (Set.range (Sum.elim F.fvec f₁)) := by
  set f := F.fvec with hf
  set Z₁ := gram S f₁ f with hZ₁def
  set l := Fin.last r with hl
  set Γ' := gram S f₁ f₁ with hΓ'

  have hfe : ∀ a : Fin r, f (Fin.castSucc a) = F.e a := fun a => by simp [hf, FlagG.fvec]
  have hfz : f l = F.z := by simp [hf, hl, FlagG.fvec]
  have hΓ : ∀ i j, (i ≠ l ∨ j ≠ l) → gram S f f i j = 0 := by
    intro i j hij
    simp only [gram]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hl.symm (by simpa using hij)
      | cast b =>
        rw [hfz, hfe, ← LinearMap.IsSymm.eq_iff S.herm]
        exact F.z_orth b
    | cast a =>
      induction j using Fin.lastCases with
      | last => rw [hfz, hfe]; exact F.z_orth a
      | cast b => rw [hfe, hfe]; exact F.e_iso a b
  have hΓ'0 : ∀ i j, (i ≠ l ∨ j ≠ l) → Γ' i j = 0 := fun i j h => h1 i j h
  have hΓ'h : Γ'ᴴ = Γ' := (gram_swap f₁ f₁).symm

  set k : Fin (r + 1) → E := fun b => Z.adjugate b l with hk
  set k₁ : Fin (r + 1) → E := fun b => Z₁.adjugate b l with hk₁
  have hZk : Z *ᵥ k = Z.det • Pi.single l 1 := mulVec_adjCol Z
  have hZk₁ : Z₁ *ᵥ k₁ = Z₁.det • Pi.single l 1 := mulVec_adjCol Z₁
  have hu₁ : IsUnit Z₁.det := isUnit_iff_ne_zero.2 hZ₁
  have hu : IsUnit Z.det := isUnit_iff_ne_zero.2 hZ
  set P := Z₁⁻¹ * Z with hP
  have hZ₁P : Z₁ * P = Z := Matrix.mul_nonsing_inv_cancel_left Z₁ Z hu₁
  clear_value P
  have hPk : P *ᵥ k = (Z.det / Z₁.det) • k₁ := by
    have h0 : Z₁ *ᵥ (P *ᵥ k - (Z.det / Z₁.det) • k₁) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hZ₁P, hZk, Matrix.mulVec_smul, hZk₁, smul_smul,
        div_mul_cancel₀ _ hZ₁, sub_self]
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hZ₁ h0)
  have hkl : k l = leadMinorE Z r := adj_last Z
  have hPkl : (P *ᵥ k) l = k l := by
    rw [hPk, Pi.smul_apply, smul_eq_mul, hkl]
    show Z.det / Z₁.det * Z₁.adjugate l l = _
    rw [adj_last Z₁]
    field_simp
    rw [mul_comm, hx]
    ring

  set H := Γ' - Pᴴ * Γ' * P with hH
  have hHh : Hᴴ = H := by
    simp only [hH, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΓ'h,
      Matrix.mul_assoc]
  have hkHk : star k ⬝ᵥ (H *ᵥ k) = 0 := by
    have e1 : star k ⬝ᵥ ((Pᴴ * Γ' * P) *ᵥ k) = star (P *ᵥ k) ⬝ᵥ (Γ' *ᵥ (P *ᵥ k)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    rw [hH, Matrix.sub_mulVec, dotProduct_sub, e1, quad_last Γ' hΓ'0, quad_last Γ' hΓ'0, hPkl, sub_self]
  have hk0 : k ≠ 0 := by
    intro h
    have := hZk
    rw [h, Matrix.mulVec_zero] at this
    have h' := congrFun this l
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h'
    exact hZ h'.symm
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk0
  set ℓ : Fin (r + 1) → E := fun i => if i = j then star (k j)⁻¹ else 0 with hℓ
  have hℓk : star ℓ ⬝ᵥ k = 1 := by
    simp only [dotProduct, Pi.star_apply, hℓ]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, star_star]
      exact inv_mul_cancel₀ hj
    · intro i _ hi; simp [if_neg hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  set M := solM H k ℓ with hM
  have hMH : M + Mᴴ = H := solM_add H hHh k ℓ
  have hMk : M *ᵥ k = 0 := solM_mulVec H k ℓ hkHk hℓk

  set Q := (M * Z⁻¹)ᴴ with hQ
  have hQZ : Qᴴ * Z = M := by
    rw [hQ, Matrix.conjTranspose_conjTranspose, Matrix.nonsing_inv_mul_cancel_right Z M hu]
  have hZinv : Z⁻¹ *ᵥ Pi.single l 1 = (Z.det)⁻¹ • k := by
    have h0 : Z *ᵥ (Z⁻¹ *ᵥ Pi.single l 1 - (Z.det)⁻¹ • k) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z hu, Matrix.one_mulVec,
        Matrix.mulVec_smul, hZk, smul_smul, inv_mul_cancel₀ hZ, one_smul, sub_self]
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hZ h0)
  have hQl : ∀ b, Q l b = 0 := by
    intro b
    have e : (M * Z⁻¹) *ᵥ Pi.single l 1 = 0 := by
      rw [← Matrix.mulVec_mulVec, hZinv, Matrix.mulVec_smul, hMk, smul_zero]
    have e' := congrFun e b
    rw [Matrix.mulVec_single_one] at e'
    simp only [hQ, Matrix.conjTranspose_apply]
    rw [show (M * Z⁻¹) b l = 0 from e', star_zero]
  have hΓQ : gram S f f * Q = 0 := mul_eq_zero_of_last _ Q hΓ hQl

  set f₂ : Fin (r + 1) → S.V := comb S f₁ P + comb S f Q with hf₂
  have hZ2 : gram S f₂ f = Z := by
    rw [hf₂, gram_add_left, gram_comb_left, gram_comb_left, ← hZ₁def, hZ₁P, hΓQ, add_zero]
  have hG2 : gram S f₂ f₂ = Γ' := by
    have e1 : gram S f₂ f₁ = Γ' * P + Z₁ᴴ * Q := by
      rw [hf₂, gram_add_left, gram_comb_left, gram_comb_left, gram_swap f₁ f]
    have e2 : Pᴴ * (Z₁ᴴ * Q) = Mᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hZ₁P, ← hQZ, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    calc gram S f₂ f₂ = gram S f₂ (comb S f₁ P) + gram S f₂ (comb S f Q) := by rw [hf₂, gram_add_right]
      _ = Pᴴ * (Γ' * P + Z₁ᴴ * Q) + Qᴴ * Z := by rw [gram_comb_right, gram_comb_right, e1, hZ2]
      _ = Pᴴ * Γ' * P + (M + Mᴴ) := by rw [Matrix.mul_add, e2, hQZ, Matrix.mul_assoc]; abel
      _ = Γ' := by rw [hMH, hH]; abel
  have hG2e : ∀ a b, S.hT (f₂ a) (f₂ b) = S.hT (f₁ a) (f₁ b) := fun a b => congrFun (congrFun hG2 a) b
  have hind : LinearIndependent E (fun a : Fin r => f₂ (Fin.castSucc a)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    set c : Fin (r + 1) → E := Fin.snoc g 0 with hc
    have hsum : ∑ b, c b • f₂ b = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [hc, Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
      exact hg
    have hZc : Z *ᵥ c = 0 := by
      ext i
      have := congrArg (S.hT (f i)) hsum
      rw [map_sum, map_zero] at this
      simp only [map_smul, smul_eq_mul] at this
      rw [← hZ2]
      simpa [Matrix.mulVec, dotProduct, gram, mul_comm] using this
    have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hZ hZc) (Fin.castSucc a)
    simpa [hc] using this
  have hiso : ∀ a b : Fin r, S.hT (f₂ (Fin.castSucc a)) (f₂ (Fin.castSucc b)) = 0 := fun a b => by
    rw [hG2e]; exact h1 _ _ (Or.inl (Fin.castSucc_lt_last a).ne)
  have horth : ∀ a : Fin r, S.hT (f₂ (Fin.castSucc a)) (f₂ l) = 0 := fun a => by
    rw [hG2e]; exact h1 _ _ (Or.inl (Fin.castSucc_lt_last a).ne)
  have hnorm : S.hT (f₂ l) (f₂ l) = -T' := by rw [hG2e]; exact h2
  let F₂ : FlagG S r T' := ⟨fun a => f₂ (Fin.castSucc a), f₂ l, hind, hiso, horth, hnorm⟩
  have hfv : F₂.fvec = f₂ := Fin.snoc_init_self f₂
  refine ⟨F₂, ?_, ?_, ?_⟩
  · ext a b
    simp only [Zhat, brS, hfv]
    exact congrFun (congrFun hZ2 a) b
  · rw [hfv]
    have hom2 : om S f f₂ = (Z.det / Z₁.det) • om S f f₁ + ∑ a, (Q *ᵥ k) a • f a := by
      simp only [om, hZ2]
      rw [show (∑ b, Z.adjugate b (Fin.last r) • f₂ b) = ∑ b, k b • f₂ b from rfl, hf₂]
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [sum_comb, sum_comb, hPk]
      simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
      rfl
    have hx0 : (Q *ᵥ k) l = 0 := by
      simp only [Matrix.mulVec, dotProduct, hQl, zero_mul, Finset.sum_const_zero]
    rw [hom2, smul_add, smul_smul, mul_div_cancel₀ _ hZ₁, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact F.X.neg_mem (F.X.smul_mem _ (sum_mem_X F _ hx0))
  · intro b
    rw [hfv, hf₂]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨Sum.inr c, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inl a, rfl⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
