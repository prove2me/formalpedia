-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.adapted_vector_pairing_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:11:56.493077+00:00
-- url     : https://prove2.me/submissions/92fb80e2-1a5d-4013-a796-b85d8af5848c

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_93.hex_81.Thm_Formalism_IndefR_Seed_FrmC_diag_disj
import Theorems.hex_00.hex_80.Thm_Formalism_IndefR_Seed_FrmC_raw_ee
import Theorems.hex_69.hex_21.Thm_Formalism_IndefR_Seed_FrmC_raw_ff
import Theorems.hex_61.hex_17.Thm_Formalism_IndefR_Seed_FrmC_raw_ef
import Theorems.hex_ef.hex_13.Thm_Formalism_IndefR_Seed_FrmC_raw_line_self_pairing
import Theorems.hex_76.hex_59.Thm_Formalism_IndefR_Seed_FrmC_raw_zE
import Theorems.hex_60.hex_77.Thm_Formalism_IndefR_Seed_FrmC_rawE_low
import Theorems.hex_74.hex_ab.Thm_Formalism_IndefR_Seed_FrmC_rawEv_low
import Theorems.hex_32.hex_95.Thm_Formalism_IndefR_Seed_FrmC_rawZ_low
import Theorems.hex_43.hex_ed.Thm_Formalism_IndefR_Seed_FrmC_rank_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (R : Ranks) (pz : E) (T : ℕ) (hpz : star pz * pz = (T : E)) (lam : E) (hlam : lam + star lam = 1) (j : ℕ)
    (hjm : j < R.m) :
    (∀ i < (R.m - 1 - j) / 2, ∀ l < (R.m - 1 - j) / 2,
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) i))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam l)) = (if i = l then 1 else 0) ∧
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) i))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) l)) = 0 ∧
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam i))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam l)) = 0) ∧
    ((R.m - 1 - j) % 2 = 1 →
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz))
          ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz)) = -(T : E) ∧
      ∀ i < (R.m - 1 - j) / 2,
        Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawE _ (R.N j) (R.m - 1 - j) i)) = 0 ∧
        Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawZ _ (R.N j) (R.m - 1 - j) pz))
            ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm (rawEv _ (R.N j) (R.m - 1 - j) lam i)) = 0) ∧
    ∀ x : Fin (R.N j) → E, ∀ i' < R.m - 1 - j,
      Examples₂.diagForm (R.rankY j) (Examples₂.negTail (R.rankY j) ((R.m - j) / 2)) (Examples₂.extLE (R.N j) (R.rankY j) x)
        ((Pi.basisFun E (Fin (R.rankY j))).equivFun.symm
          (if i' < (R.m - 1 - j) / 2 then rawE _ (R.N j) (R.m - 1 - j) i'
            else if (R.m - 1 - j) % 2 = 1 ∧ i' = (R.m - 1 - j) / 2 then rawZ _ (R.N j) (R.m - 1 - j) pz
            else rawEv _ (R.N j) (R.m - 1 - j) lam (R.m - 1 - j - 1 - i'))) = 0 := by
  simp only [Pi.basisFun_equivFun, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  have hn : R.rankY j = R.N j + (R.m - 1 - j) := rank_sub R j hjm
  have hneg : ∀ x : Fin (R.rankY j), Examples₂.negTail (R.rankY j) ((R.m - j) / 2) x =
      decide (R.N j + (R.m - 1 - j) / 2 ≤ (x : ℕ)) := by
    intro x
    simp only [Examples₂.negTail, decide_eq_decide]
    omega
  refine ⟨fun i hi l hl => ⟨raw_ef _ _ _ _ hn hneg lam hlam hi hl, raw_ee _ _ _ _ hn hneg hi hl, raw_ff _ _ _ _ hn hneg lam hi hl⟩,
    fun hc => ⟨raw_line_self_pairing _ _ _ _ hn hneg hc pz T hpz, fun i hi => raw_zE _ _ _ _ hn hc pz lam hi⟩, fun x i' _ => ?_⟩
  refine diag_disj _ _ _ _ fun idx => ?_
  by_cases hidx : (idx : ℕ) < R.N j
  · right
    split_ifs
    · exact rawE_low _ _ _ _ idx hidx
    · exact rawZ_low _ _ _ _ idx hidx
    · exact rawEv_low _ _ _ lam _ idx hidx
  · left
    exact Examples₂.extLE_of_le _ _ x idx (by omega)
end Formalism.IndefR.Seed.FrmC
