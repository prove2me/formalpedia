-- Prove2me | Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:30:33.728781+00:00
-- url     : https://prove2.me/theorems/338c02b7-f98e-52b5-92bc-92a5e8aa5990
-- title:
--   Re Im ESymm Add
-- statement:
--   Definitions and structural lemmas for Re Im ESymm Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ReImESymmAdd.lean

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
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
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_c2.hex_1c.Thm_Formalism_HC_HostRaw_mem_F_iff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_81.hex_92.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_F_iff
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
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
attribute [local simp] Formalism.L2.S.locC_Fp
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
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
theorem conj_conj (x : D.host.E) : D.host.conj (D.host.conj x) = x := by
  first
    | exact Formalism.HC.HostRaw.conj_conj _ x
    | exact Formalism.HC.HostRaw.conj_conj x
    | exact D.host.conj_conj x
theorem mem_inv_coeF {J : Ideal (𝓞 D.host.F)} (hJ : J ≠ ⊥) (x : D.host.F) :
    x ∈ ((J : FIF))⁻¹ ↔ ∀ y ∈ J, ∃ o : 𝓞 D.host.F, (o : D.host.F) = x * (y : D.host.F) := by
  have hJ' : (J : FIF) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJ
  rw [FractionalIdeal.mem_inv_iff hJ']
  simp only [FractionalIdeal.mem_one_iff, FractionalIdeal.mem_coeIdeal, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  first
    | done
    | exact Iff.rfl
    | rfl
theorem dF_ne (n : ℕ) : differentIdeal ℤ (𝓞 D.host.F) ^ n ≠ ⊥ := by
  first
    | exact pow_ne_zero n (by simpa [← Ideal.zero_eq_bot] using
        (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 D.host.F)))
    | (intro h
       apply dI_ne_bot (D := D) n
       show Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)) ^ n = ⊥
       rw [← Ideal.map_pow, h, Ideal.map_bot])
theorem coe_algO (z : 𝓞 D.host.F) :
    ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) z : 𝓞 D.host.E) : D.host.E) = (((z : D.host.F)) : D.host.E) := rfl
theorem contr (n : ℕ) (y : D.host.F) :
    (y : D.host.E) ∈ (((dI D ^ n : Ideal (𝓞 D.host.E)) : FIE))⁻¹ ↔
      y ∈ (((differentIdeal ℤ (𝓞 D.host.F) ^ n : Ideal (𝓞 D.host.F)) : FIF))⁻¹ := by
  constructor
  · intro hy
    rw [mem_inv_coeF (dF_ne n) y]
    rw [mem_inv_coe (dI_ne_bot (D := D) n)] at hy
    intro w hw
    have hw' : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) w ∈ dI D ^ n := by
      show _ ∈ (Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F))) ^ n
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hw
    obtain ⟨o, ho⟩ := hy _ hw'
    rw [coe_algO] at ho
    have hint : IsIntegral ℤ (((y * w : D.host.F) : D.host.E)) := by
      rw [Subfield.coe_mul, ← ho]
      exact NumberField.RingOfIntegers.isIntegral_coe o
    have hint' : IsIntegral ℤ (y * w : D.host.F) := by
      first
        | exact (isIntegral_algHom_iff (D.host.F.subtype.toIntAlgHom) Subtype.val_injective).mp hint
        | exact (isIntegral_algHom_iff (D.host.F.subtype.toIntAlgHom) (RingHom.injective _)).mp hint
    exact ⟨⟨y * w, hint'⟩, rfl⟩
  · intro hy
    rw [mem_inv_coeF (dF_ne n) y] at hy
    rw [mem_inv_coe (dI_ne_bot (D := D) n)]
    intro z hz
    have hz' : z ∈ Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F) ^ n) := by
      rw [Ideal.map_pow]
      exact hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨o', ho'⟩ := hy w hw
      refine ⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) o', ?_⟩
      rw [coe_algO, coe_algO, ho', Subfield.coe_mul]
    · first
        | exact ⟨0, by simp⟩
        | exact ⟨0, (mul_zero _).symm⟩
    · rintro a b _ _ ⟨oa, ha⟩ ⟨ob, hb⟩
      refine ⟨oa + ob, ?_⟩
      show (oa : D.host.E) + ob = _ * ((a : D.host.E) + b)
      rw [ha, hb]
      ring
    · rintro r a _ ⟨oa, ha⟩
      refine ⟨r * oa, ?_⟩
      show (r : D.host.E) * oa = _ * ((r : D.host.E) * a)
      rw [ha]
      ring
def omg (D : D7) : D.host.E := (1 + D.host.sqrtMinusD) / 2
theorem sqrtMinusD_int : IsIntegral ℤ (D.host.sqrtMinusD) := by
  have h : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := D.host.sqd_sq
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (D.host.d : ℤ), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
  simp [h]
variable (X : HidaSetting D)
abbrev nIm (a : Fin D.R.rS) : ℕ := 2 * (D.R.rS - (a : ℕ))
abbrev IIm (a : Fin D.R.rS) : FIE := ((dI D ^ nIm a : Ideal (𝓞 D.host.E)) : FIE)⁻¹
theorem IIm_mul_int (a : Fin D.R.rS) {t : D.host.E} (ht : t ∈ IIm a) (o : 𝓞 D.host.E) : (o : D.host.E) * t ∈ IIm a := by
  have h := (IIm a : Submodule (𝓞 D.host.E) D.host.E).smul_mem o ht
  rw [Algebra.smul_def] at h
  exact h
abbrev JF (a : Fin D.R.rS) : FIF := ((differentIdeal ℤ (𝓞 D.host.F) ^ nIm a : Ideal (𝓞 D.host.F)) : FIF)⁻¹
theorem mem_JF (a : Fin D.R.rS) (y : D.host.F) : y ∈ JF a ↔ (y : D.host.E) ∈ IIm a := (contr (nIm a) y).symm
def Ahalf (a : Fin D.R.rS) : FIF := FractionalIdeal.spanSingleton _ (2⁻¹ : D.host.F) * JF a
def reImHom : (InfinitePlace X.B.I.F → ℂ) →+ (InfinitePlace X.B.I.F → ℝ) × (InfinitePlace X.B.I.F → ℝ) where
  toFun z := (fun v => (z v).re, fun v => (z v).im)
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
def ΓIm (a : Fin D.R.rS) : AddSubgroup ((InfinitePlace X.B.I.F → ℝ) × (InfinitePlace X.B.I.F → ℝ)) :=
  ((IIm a : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup).map ((reImHom X).comp (embVHom X))
def sF (t : D.host.E) : D.host.F := ⟨t + D.host.conj t, (mem_F_iff _).2 (by rw [map_add, conj_conj, add_comm])⟩
def Ssub (a : Fin D.R.rS) : AddSubgroup D.host.E where
  carrier := {t | t ∈ IIm a ∧ D.host.conj t = -t}
  zero_mem' := ⟨(IIm a : Submodule (𝓞 D.host.E) D.host.E).zero_mem, by simp⟩
  add_mem' ha hb := ⟨(IIm a : Submodule (𝓞 D.host.E) D.host.E).add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, neg_add]⟩
  neg_mem' ha := ⟨(IIm a : Submodule (𝓞 D.host.E) D.host.E).neg_mem ha.1, by rw [map_neg, ha.2]⟩
def imVHom : D.host.E →+ (InfinitePlace X.B.I.F → ℝ) where
  toFun t := fun v => (embS D (X.pl v) t).im
  map_zero' := by funext v; simp
  map_add' a b := by funext v; simp
def bbSub (a : Fin D.R.rS) : Submodule (𝓞 D.host.F) D.host.F where
  carrier := {y | D.host.sqrtMinusD * (y : D.host.E) ∈ IIm a}
  add_mem' {y z} hy hz := by
    show D.host.sqrtMinusD * ((y + z : D.host.F) : D.host.E) ∈ IIm a
    rw [Subfield.coe_add, mul_add]; exact (IIm a : Submodule (𝓞 D.host.E) D.host.E).add_mem hy hz
  zero_mem' := by
    show D.host.sqrtMinusD * ((0 : D.host.F) : D.host.E) ∈ IIm a
    rw [Subfield.coe_zero, mul_zero]; exact (IIm a : Submodule (𝓞 D.host.E) D.host.E).zero_mem
  smul_mem' c y hy := by
    show D.host.sqrtMinusD * ((c • y : D.host.F) : D.host.E) ∈ IIm a
    have : ((c • y : D.host.F) : D.host.E) =
        ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c : 𝓞 D.host.E) : D.host.E) * (y : D.host.E) := by
      rw [coe_algO, Algebra.smul_def, Subfield.coe_mul]
    rw [this, mul_left_comm]; exact IIm_mul_int a hy _
theorem coeF_nat (n : ℕ) : ((n : D.host.F) : D.host.E) = (n : D.host.E) := by
  first
    | simp
    | norm_cast
    | exact map_natCast D.host.F.subtype n
theorem bb_le (a : Fin D.R.rS) :
    bbSub a ≤ ((FractionalIdeal.spanSingleton _ ((D.host.d : D.host.F))⁻¹ * JF a : FIF) : Submodule (𝓞 D.host.F) D.host.F) := by
  intro y hy
  have hy' : D.host.sqrtMinusD * (y : D.host.E) ∈ IIm a := hy
  have hd : (D.host.d : D.host.F) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Nat.zero_le _).trans_lt D.host.qd_big.2).ne'
  have h2 : D.host.sqrtMinusD ^ 2 = -(D.host.d : D.host.E) := D.host.sqd_sq
  have hm : -(D.host.sqrtMinusD * (D.host.sqrtMinusD * (y : D.host.E))) ∈ IIm a :=
    (IIm a : Submodule (𝓞 D.host.E) D.host.E).neg_mem
      (IIm_mul_int a hy' ⟨D.host.sqrtMinusD, sqrtMinusD_int⟩)
  rw [FractionalIdeal.mem_coe, FractionalIdeal.mem_singleton_mul]
  refine ⟨(D.host.d : D.host.F) * y, ?_, ?_⟩
  · rw [mem_JF]
    convert hm using 1
    rw [Subfield.coe_mul, coeF_nat]
    linear_combination (y : D.host.E) * h2
  · rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
def bbF (a : Fin D.R.rS) : FIF := ⟨bbSub a, FractionalIdeal.isFractional_of_le (bb_le a)⟩
def cIm (v : InfinitePlace X.B.I.F) : ℝ := (embS D (X.pl v) D.host.sqrtMinusD).im
abbrev toF {a : Fin D.R.rS} (x : CSpc (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a) : CBlk D.R.rS)) :
    InfinitePlace X.B.I.F → ℝ := x
def reImE : (InfinitePlace X.B.I.F → ℂ) ≃ᵐ (InfinitePlace X.B.I.F → ℝ) × (InfinitePlace X.B.I.F → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ => Complex.measurableEquivRealProd)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (InfinitePlace X.B.I.F))
end Formalism.L2.SG.Pf.NcReal.JX.CovB


