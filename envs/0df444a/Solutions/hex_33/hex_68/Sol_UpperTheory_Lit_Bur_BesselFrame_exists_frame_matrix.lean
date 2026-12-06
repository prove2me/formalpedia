-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BesselFrame.exists_frame_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:41.126062+00:00
-- url     : https://prove2.me/submissions/38e95961-5dba-4a92-ad9d-db91008a8e8c

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Theorems.hex_73.hex_11.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_eI
import Theorems.hex_99.hex_ae.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_bl
import Theorems.hex_96.hex_e7.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_w
import Theorems.hex_72.hex_3f.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_es
import Theorems.hex_bc.hex_9c.Thm_UpperTheory_Lit_Bur_BesselFrame_pos_cases
import Theorems.hex_49.hex_c4.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ee
import Theorems.hex_25.hex_0e.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_eb
import Theorems.hex_e1.hex_45.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ew
import Theorems.hex_ee.hex_df.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_es
import Theorems.hex_fb.hex_b8.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bb
import Theorems.hex_42.hex_12.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bw
import Theorems.hex_53.hex_7d.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bs
import Theorems.hex_a6.hex_19.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ww
import Theorems.hex_1c.hex_e4.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ws
import Theorems.hex_d7.hex_8e.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ss
import Theorems.hex_e8.hex_f3.Thm_UpperTheory_Lit_Bur_BesselFrame_bf_symm
import Theorems.hex_bc.hex_08.Thm_UpperTheory_Lit_Bur_BesselFrame_entry_eq
import Theorems.hex_fa.hex_cd.Thm_UpperTheory_Lit_Bur_BesselFrame_vec_eq
import Theorems.hex_6d.hex_2f.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_symm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_PointAtPlaceHom_entry_eq
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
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
import Theorems.hex_fe.hex_1b.Thm_PI_HwUniqW_Hpk_mul_self
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
namespace UpperTheory.Lit.Bur.BesselFrame
theorem _root_.solution {m r : ℕ} {J : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} (hH : Jᴴ = J)
    {Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ} {e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ}
    {y : Fin (2 * r + m + 1) → ℂ} (h1 : Faᴴ * J * Fa = 1) (h2 : eᴴ * J * e = 0) (h3 : fᴴ * J * f = 0)
    (h4 : eᴴ * J * f = 1) (h5 : Faᴴ * J * e = 0) (h6 : Faᴴ * J * f = 0) (h7 : (Faᴴ * J) *ᵥ y = 0)
    (h8 : (eᴴ * J) *ᵥ y = 0) (h9 : (fᴴ * J) *ᵥ y = 0) (h10 : Formalism.QuantumDeterminants.herm J y y = -1) :
    ∃ Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ, Q * Qi = 1 ∧ Qi * Q = 1 ∧
      Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r ∧ Q * colE m r = e ∧ Q * colW m r = Fa ∧
      Q *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI m r (Fin.last m)) = y := by
  set Q := frameMat e f Fa y with hQ
  have ce : ∀ a, (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) = fun k => e k a :=
    fun a => funext fun k => frameMat_eI e f Fa y k a
  have cb : ∀ a, (fun k => Q k (PI.HwUniqW.bl m r a)) = fun k => Fa k a :=
    fun a => funext fun k => frameMat_bl e f Fa y k a
  have cw : (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) = y :=
    funext fun k => frameMat_w e f Fa y k
  have cs : ∀ a, (fun k => Q k (Formalism.QuantumDeterminants.esI m r a)) = fun k => f k a :=
    fun a => funext fun k => frameMat_es e f Fa y k a
  have sym : ∀ i j, bf J (fun k => Q k i) (fun k => Q k j) = Formalism.QuantumDeterminants.Hpk m r i j →
      bf J (fun k => Q k j) (fun k => Q k i) = Formalism.QuantumDeterminants.Hpk m r j i := fun i j h => by
    rw [bf_symm hH, h, hpk_symm i j]
  have pee : ∀ a b, bf J (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.eI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.eI m r a) (Formalism.QuantumDeterminants.eI m r b) := fun a b => by
    rw [ce, ce, ← entry_eq, h2, hpk_ee]; rfl
  have peb : ∀ a b, bf J (fun k => Q k (PI.HwUniqW.bl m r b)) (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r b) (Formalism.QuantumDeterminants.eI m r a) := fun a b => by
    refine sym _ _ ?_
    rw [ce, cb, bf_symm hH, ← entry_eq, h5, hpk_eb]; simp
  have pew : ∀ a, bf J (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.eI m r a) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := fun a => by
    rw [ce, cw, ← vec_eq, h8, hpk_ew]; rfl
  have pes : ∀ a b, bf J (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.eI m r a) (Formalism.QuantumDeterminants.esI m r b) := fun a b => by
    rw [ce, cs, ← entry_eq, h4, hpk_es]
  have pbb : ∀ a b, bf J (fun k => Q k (PI.HwUniqW.bl m r a)) (fun k => Q k (PI.HwUniqW.bl m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r a) (PI.HwUniqW.bl m r b) := fun a b => by
    rw [cb, cb, ← entry_eq, h1, hpk_bb]
  have pbw : ∀ a, bf J (fun k => Q k (PI.HwUniqW.bl m r a)) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r a) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := fun a => by
    rw [cb, cw, ← vec_eq, h7, hpk_bw]; rfl
  have pbs : ∀ a b, bf J (fun k => Q k (PI.HwUniqW.bl m r a)) (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r a) (Formalism.QuantumDeterminants.esI m r b) := fun a b => by
    rw [cb, cs, ← entry_eq, h6, hpk_bs]; rfl
  have pww : bf J (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.wI m r (Fin.last m)) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := by
    rw [cw, hpk_ww]; exact h10
  have pws : ∀ b, bf J (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.esI m r b) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := fun b => by
    refine sym _ _ ?_
    rw [cs, cw, bf_symm hH, ← vec_eq, h9, hpk_ws]; simp
  have pss : ∀ a b, bf J (fun k => Q k (Formalism.QuantumDeterminants.esI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.esI m r a) (Formalism.QuantumDeterminants.esI m r b) := fun a b => by
    rw [cs, cs, ← entry_eq, h3, hpk_ss]; rfl
  have key : Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r := by
    ext i j
    rw [entry_eq]
    rcases pos_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩ <;>
      rcases pos_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl | ⟨b, rfl⟩
    · exact pee a b
    · exact sym _ _ (peb a b)
    · exact pew a
    · exact pes a b
    · exact peb b a
    · exact pbb a b
    · exact pbw a
    · exact pbs a b
    · exact sym _ _ (pew b)
    · exact sym _ _ (pbw b)
    · exact pww
    · exact sym _ _ (pws b)
    · exact sym _ _ (pes b a)
    · exact sym _ _ (pbs b a)
    · exact pws a
    · exact pss a b
  have hsq : Formalism.QuantumDeterminants.Hpk m r * Formalism.QuantumDeterminants.Hpk m r = 1 := PI.HwUniqW.Hpk_mul_self
  have hinv : (Formalism.QuantumDeterminants.Hpk m r * Qᴴ * J) * Q = 1 := by
    rw [Matrix.mul_assoc (Formalism.QuantumDeterminants.Hpk m r), Matrix.mul_assoc (Formalism.QuantumDeterminants.Hpk m r), key, hsq]
  refine ⟨Q, Formalism.QuantumDeterminants.Hpk m r * Qᴴ * J, mul_eq_one_comm.1 hinv, hinv, key, ?_, ?_, ?_⟩
  · ext i a
    rw [Matrix.mul_apply]
    simp only [colE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact frameMat_eI e f Fa y i a
  · ext i a
    rw [Matrix.mul_apply]
    simp only [colW, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact frameMat_bl e f Fa y i a
  · funext i
    simp only [Formalism.QuantumDeterminants.bvec, Matrix.mulVec_single_one]
    exact frameMat_w e f Fa y i
end UpperTheory.Lit.Bur.BesselFrame
