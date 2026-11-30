-- Prove2me | solution 2 for WlocSk.NB.continuous_nilpotent_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:23:40.630789+00:00
-- url     : https://prove2.me/submissions/e6177be0-4462-4d6f-959c-db01a17e49e1

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_1e.hex_42.Thm_WlocSk_NB_continuous_cA
import Theorems.hex_89.hex_58.Thm_WlocSk_NB_continuous_cB
import Theorems.hex_be.hex_02.Thm_WlocSk_NB_continuous_cF
import Theorems.hex_51.hex_c5.Thm_WlocSk_NB_continuous_cE
import Theorems.hex_e0.hex_06.Thm_WlocSk_NB_continuous_cK
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ww
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_ss
section
open Matrix Formalism.QuantumDeterminants
noncomputable section
namespace WlocSk.NB
variable {k r : ℕ}
section mk
variable (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
end mk
private theorem contMk_lemma {A : (CI k r → ℂ) × (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    {B : (CI k r → ℂ) × (Fin r → ℝ) → Matrix (Fin r) (Fin (k + 1)) ℂ}
    {C : (CI k r → ℂ) × (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    {E : (CI k r → ℂ) × (Fin r → ℝ) → Matrix (Fin (k + 1)) (Fin r) ℂ}
    {F : (CI k r → ℂ) × (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hE : Continuous E) (hF : Continuous F) :
    Continuous fun t => mkM (A t) (B t) (C t) (E t) (F t) := by
  refine continuous_matrix fun i j => ?_
  obtain ⟨p, rfl⟩ := (posE k r).surjective i
  obtain ⟨q, rfl⟩ := (posE k r).surjective j
  simp only [mkM, Equiv.symm_apply_apply]
  rcases p with a | j' | a <;> rcases q with b | c | b <;> simp only [blk] <;>
    first
    | exact continuous_const
    | exact hA.matrix_elem _ _
    | exact hB.matrix_elem _ _
    | exact hC.matrix_elem _ _
    | exact hE.matrix_elem _ _
    | exact hF.matrix_elem _ _
end WlocSk.NB
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => phi0 t.1 t.2 := by
  have hA : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cA t.1 := continuous_cA.comp continuous_fst
  have hB : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cB t.1 := continuous_cB.comp continuous_fst
  have hE : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cE t.1 := continuous_cE.comp continuous_fst
  have hF : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cF t.1 := continuous_cF.comp continuous_fst
  have hD : Continuous fun _ : (CI k r → ℂ) × (Fin r → ℝ) => dD k := continuous_const
  have hM : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => cM t.1 t.2 :=
    continuous_cK.sub (((hE.matrix_conjTranspose.matrix_mul hD).matrix_mul hE).const_smul (1 / 2 : ℂ))
  exact contMk_lemma hA hB (hA.matrix_mul hM) hE hF
end WlocSk.NB
