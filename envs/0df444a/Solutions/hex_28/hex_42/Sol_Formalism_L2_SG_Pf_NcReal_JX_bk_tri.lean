-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.bk_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:44:36.992503+00:00
-- url     : https://prove2.me/submissions/b2fd6485-97c8-416e-a3bc-0ef650d4838f

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_10.hex_be.Thm_Formalism_L2_SG_Pf_NcReal_JX_sclT_ne
import Theorems.hex_95.hex_a5.Thm_Formalism_L2_SG_Pf_NcReal_JX_kcore0
import Theorems.hex_94.hex_00.Thm_Formalism_L2_SG_Pf_NcReal_JX_cK_agree
import Theorems.hex_3f.hex_73.Thm_Formalism_L2_SG_Pf_NcReal_JX_cAB_agree
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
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
import Theorems.hex_08.hex_e3.Thm_WlocSk_NB_bA_mk
import Theorems.hex_ea.hex_ff.Thm_WlocSk_NB_bB_mk
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution {T : ℝ} (hT : 0 < T) (p : CBlk r) (x x' y y' : ∀ q : CBlk r, CSpc ι k q)
    (hxy : ∀ q, cHgt q < cHgt p → x q = x' q ∧ y q = y' q) : Bk T p x y = Bk T p x' y' := by
  have ag : ∀ q, cHgt q < cHgt p → x q = x' q := fun q h => (hxy q h).1
  have ag' : ∀ q, cHgt q < cHgt p → y q = y' q := fun q h => (hxy q h).2
  rcases p with ((p | b) | (p | a))
  ·
    obtain ⟨⟨b, a⟩, hba⟩ := p
    funext v
    show WlocSk.NB.shG (ph0 (chAt T x v)) (chAt T y v).1 (Sum.inl ⟨(b, a), hba⟩) - x (Sum.inl (Sum.inl ⟨(b, a), hba⟩)) v =
      WlocSk.NB.shG (ph0 (chAt T x' v)) (chAt T y' v).1 (Sum.inl ⟨(b, a), hba⟩) - x' (Sum.inl (Sum.inl ⟨(b, a), hba⟩)) v
    simp only [WlocSk.NB.shG, ph0, WlocSk.NB.phi0, WlocSk.NB.bA_mk]
    rw [sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · simp only [if_pos hba, WlocSk.NB.cA, dif_pos hba, dif_neg (lt_irrefl a), if_pos rfl, ite_true, mul_one]
      rfl
    · intro c _ hca
      by_cases hbc : b < c
      · simp only [if_pos hbc]
        rcases lt_or_gt_of_ne hca with h | h
        · have e1 : x (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) = x' (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) :=
            ag _ (by show c.val - b.val < a.val - b.val; omega)
          have e2 : y (Sum.inl (Sum.inl ⟨(c, a), h⟩)) = y' (Sum.inl (Sum.inl ⟨(c, a), h⟩)) :=
            ag' _ (by show a.val - c.val < a.val - b.val; omega)
          simp only [WlocSk.NB.cA, dif_pos hbc, dif_pos h]
          show x (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) v * y (Sum.inl (Sum.inl ⟨(c, a), h⟩)) v -
            x' (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) v * y' (Sum.inl (Sum.inl ⟨(c, a), h⟩)) v = 0
          rw [e1, e2, sub_self]
        · simp only [WlocSk.NB.cA, dif_neg (not_lt.2 h.le), if_neg (ne_of_gt h), mul_zero, sub_self]
      · simp only [if_neg hbc, sub_self]
    · intro h; exact absurd (Finset.mem_univ a) h
  ·
    funext v j
    have hsc := sclT_ne hT (k := k) j
    have hS : ∀ xx yy : ∀ q : CBlk r, CSpc ι k q, Bk T (Sum.inl (Sum.inr b)) xx yy v j =
        sclT T j * ∑ c, (if b < c then WlocSk.NB.cA (chAt T xx v).1 b c * WlocSk.NB.cB (chAt T yy v).1 c j else 0) := by
      intro xx yy
      show sclT T j * WlocSk.NB.shG (ph0 (chAt T xx v)) (chAt T yy v).1 (Sum.inr (Sum.inl (b, j))) -
        xx (Sum.inl (Sum.inr b)) v j = _
      simp only [WlocSk.NB.shG, ph0, WlocSk.NB.phi0, WlocSk.NB.bA_mk, WlocSk.NB.bB_mk]
      have e : sclT T j * WlocSk.NB.cB (chAt T xx v).1 b j = xx (Sum.inl (Sum.inr b)) v j := by
        show sclT T j * (xx (Sum.inl (Sum.inr b)) v j / sclT T j) = _
        field_simp
      rw [mul_add, e, add_sub_cancel_right]
    rw [hS, hS]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hbc : b < c
    · have e1 : x (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) = x' (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) :=
        ag _ (by show c.val - b.val < r + (r - b.val); have := c.isLt; omega)
      have e2 : y (Sum.inl (Sum.inr c)) = y' (Sum.inl (Sum.inr c)) :=
        ag' _ (by show r + (r - c.val) < r + (r - b.val); have := c.isLt; omega)
      simp only [if_pos hbc, WlocSk.NB.cA, dif_pos hbc, WlocSk.NB.cB]
      show x (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) v * (y (Sum.inl (Sum.inr c)) v j / sclT T j) =
        x' (Sum.inl (Sum.inl ⟨(b, c), hbc⟩)) v * (y' (Sum.inl (Sum.inr c)) v j / sclT T j)
      rw [e1, e2]
    · simp only [if_neg hbc]
  ·
    obtain ⟨⟨b, a⟩, hba⟩ := p
    funext v
    have hX : ∀ q : LsNc5.LtPair r, x (Sum.inl (Sum.inl q)) = x' (Sum.inl (Sum.inl q)) ∧
        y (Sum.inl (Sum.inl q)) = y' (Sum.inl (Sum.inl q)) := fun q =>
      hxy _ (by show q.1.2.val - q.1.1.val < 2 * r + 1 + (2 * r - (b.val + a.val)); have := q.1.2.isLt; omega)
    have hR : ∀ c : Fin r, x (Sum.inl (Sum.inr c)) = x' (Sum.inl (Sum.inr c)) ∧
        y (Sum.inl (Sum.inr c)) = y' (Sum.inl (Sum.inr c)) := fun c =>
      hxy _ (by show r + (r - c.val) < 2 * r + 1 + (2 * r - (b.val + a.val)); omega)
    have hK : ∀ q : LsNc5.LtPair r, b.val + a.val < q.1.1.val + q.1.2.val →
        x (Sum.inr (Sum.inl q)) = x' (Sum.inr (Sum.inl q)) := fun q hq =>
      ag _ (by show 2 * r + 1 + (2 * r - (q.1.1.val + q.1.2.val)) < 2 * r + 1 + (2 * r - (b.val + a.val))
               have := q.1.1.isLt; have := q.1.2.isLt; omega)
    have hD : ∀ c : Fin r, b.val + a.val < 2 * c.val → x (Sum.inr (Sum.inr c)) = x' (Sum.inr (Sum.inr c)) :=
      fun c hc => ag _ (by show 2 * r + 1 + (2 * r - 2 * c.val) < 2 * r + 1 + (2 * r - (b.val + a.val))
                           have := c.isLt; omega)
    obtain ⟨hAx, hBx⟩ := cAB_agree T x x' v (fun q => (hX q).1) (fun c => (hR c).1)
    obtain ⟨hAy, hBy⟩ := cAB_agree T y y' v (fun q => (hX q).2) (fun c => (hR c).2)
    obtain ⟨h1, h2, h3⟩ := kcore0 _ _ _ _ _ _ b a hAx hBx hAy hBy (cK_agree T x x' v b a hK hD)
    show (WlocSk.NB.dlt (ph0 (chAt T x v)) (chAt T y v).1 b a - star (WlocSk.NB.dlt (ph0 (chAt T x v)) (chAt T y v).1 a b)) / 2 -
        x (Sum.inr (Sum.inl ⟨(b, a), hba⟩)) v =
      (WlocSk.NB.dlt (ph0 (chAt T x' v)) (chAt T y' v).1 b a - star (WlocSk.NB.dlt (ph0 (chAt T x' v)) (chAt T y' v).1 a b)) / 2 -
        x' (Sum.inr (Sum.inl ⟨(b, a), hba⟩)) v
    simp only [ph0] at *
    rw [h1, Matrix.add_apply, Matrix.add_apply, star_add, h3 b a, h2]
    have e1 : WlocSk.NB.cK (chAt T x v).1 (chAt T x v).2 b a = x (Sum.inr (Sum.inl ⟨(b, a), hba⟩)) v := by
      simp only [WlocSk.NB.cK, dif_pos hba]; rfl
    have e2 : WlocSk.NB.cK (chAt T x' v).1 (chAt T x' v).2 b a = x' (Sum.inr (Sum.inl ⟨(b, a), hba⟩)) v := by
      simp only [WlocSk.NB.cK, dif_pos hba]; rfl
    rw [e1, e2]
    ring
  ·
    funext v
    have hX : ∀ q : LsNc5.LtPair r, x (Sum.inl (Sum.inl q)) = x' (Sum.inl (Sum.inl q)) ∧
        y (Sum.inl (Sum.inl q)) = y' (Sum.inl (Sum.inl q)) := fun q =>
      hxy _ (by show q.1.2.val - q.1.1.val < 2 * r + 1 + (2 * r - 2 * a.val); have := q.1.2.isLt; omega)
    have hR : ∀ c : Fin r, x (Sum.inl (Sum.inr c)) = x' (Sum.inl (Sum.inr c)) ∧
        y (Sum.inl (Sum.inr c)) = y' (Sum.inl (Sum.inr c)) := fun c =>
      hxy _ (by show r + (r - c.val) < 2 * r + 1 + (2 * r - 2 * a.val); omega)
    have hK : ∀ q : LsNc5.LtPair r, a.val + a.val < q.1.1.val + q.1.2.val →
        x (Sum.inr (Sum.inl q)) = x' (Sum.inr (Sum.inl q)) := fun q hq =>
      ag _ (by show 2 * r + 1 + (2 * r - (q.1.1.val + q.1.2.val)) < 2 * r + 1 + (2 * r - 2 * a.val)
               have := q.1.1.isLt; have := q.1.2.isLt; omega)
    have hD : ∀ c : Fin r, a.val + a.val < 2 * c.val → x (Sum.inr (Sum.inr c)) = x' (Sum.inr (Sum.inr c)) :=
      fun c hc => ag _ (by show 2 * r + 1 + (2 * r - 2 * c.val) < 2 * r + 1 + (2 * r - 2 * a.val)
                           have := c.isLt; omega)
    obtain ⟨hAx, hBx⟩ := cAB_agree T x x' v (fun q => (hX q).1) (fun c => (hR c).1)
    obtain ⟨hAy, hBy⟩ := cAB_agree T y y' v (fun q => (hX q).2) (fun c => (hR c).2)
    obtain ⟨h1, h2, -⟩ := kcore0 _ _ _ _ _ _ a a hAx hBx hAy hBy (cK_agree T x x' v a a hK hD)
    show (WlocSk.NB.dlt (ph0 (chAt T x v)) (chAt T y v).1 a a).im - x (Sum.inr (Sum.inr a)) v =
      (WlocSk.NB.dlt (ph0 (chAt T x' v)) (chAt T y' v).1 a a).im - x' (Sum.inr (Sum.inr a)) v
    simp only [ph0] at *
    rw [h1, Matrix.add_apply, Complex.add_im, h2]
    simp only [WlocSk.NB.cK, lt_irrefl, dif_neg, not_false_eq_true, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    show _ + ((x (Sum.inr (Sum.inr a)) v) - (x' (Sum.inr (Sum.inr a)) v)) - x (Sum.inr (Sum.inr a)) v = _
    ring
end Formalism.L2.SG.Pf.NcReal.JX
