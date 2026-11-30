-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:46:52.309266+00:00
-- url     : https://prove2.me/submissions/5ff046d5-d149-435f-94a9-dbb7bac3094d

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_4a.hex_e9.Thm_Formalism_L2_SG_Pf_GV_expSet_eq
import Theorems.hex_06.hex_8e.Thm_P2M_Formalism_L2_SG_Pf_GV_vol_B__81bcd1373c47
import Theorems.hex_5f.hex_fb.Thm_Formalism_L2_SG_Pf_GV_vol_gLie_ball
import Theorems.hex_bc.hex_31.Thm_P2M_Formalism_L2_SG_Pf_GV_norm_lt_of_B__ff757daf6f3a
import Theorems.hex_ff.hex_b3.Thm_P2M_Formalism_L2_SG_Pf_GV_isOpen_B__60736e0a4a8c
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
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_smul
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_9f.hex_72.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_smul_2b8e29e4d5bc
import Theorems.hex_7b.hex_3f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_volU_pos__f5a26345d983
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_57.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_volU_density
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS Formalism.L2.SG.Pf.BH.Model
variable {k : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      (Formalism.REAL.muG (εT k) Set.univ).toReal * (1 - η) / (ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k)) ≤
                Gauge.ratioAt (εT k) ρ ∧
        Gauge.ratioAt (εT k) ρ ≤
          (Formalism.REAL.muG (εT k) Set.univ).toReal * (1 + η) / (ReciprocityTheory.ChartRestriction.DS.volU k * 2 ^ Fintype.card (Low k)) := by
  set mG := Formalism.REAL.muG (εT k) with hmG
  have hfin : mG Set.univ ≠ ⊤ := measure_ne_top mG _
  have h0 : mG Set.univ ≠ 0 := (isOpen_univ.measure_pos mG Set.univ_nonempty).ne'
  set μ : Measure ↥(Formalism.REAL.UJ (εT k)) := (mG Set.univ)⁻¹ • mG with hμ
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul mG (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 h0)
  have : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin]⟩
  set E := (hU k).toMeasurableEquiv with hE
  set μK : Measure ↥(ReciprocityTheory.ChartRestriction.DS.UNgrp k) := μ.map E with hμK
  have : μK.IsHaarMeasure := MulEquiv.isHaarMeasure_map μ (eU k) (cont_eU k) (cont_eU_symm k)
  have : IsProbabilityMeasure μK := Measure.isProbabilityMeasure_map E.measurable.aemeasurable
  obtain ⟨δ, hδ, hd⟩ := volU_density μK η hη
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  have hBm : MeasurableSet (Bρ k ρ) := (isOpen_Bρ ρ).measurableSet
  have hBs : ∀ x ∈ Bρ k ρ, ‖x‖ < δ := fun x hx => lt_trans (norm_lt_of_Bρ hρ hx) hρδ
  obtain ⟨hup, hlo⟩ := hd (Bρ k ρ) hBm hBs
  have hK : μK (volUSet (Bρ k ρ)) = μ (Gauge.expSet (εT k) (Metric.ball 0 ρ)) := by
    rw [hμK, MeasurableEquiv.map_apply, expSet_eq]; rfl
  have hV := vol_Bρ (k := k) hρ
  rw [← vol_gLie_ball] at hV
  set V := volume (Metric.ball (0 : ↥(Gauge.gLie (εT k))) ρ) with hVdef
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  have hK' : μK {k_1 | ∃ x ∈ Bρ k ρ, S7.toM k_1 = NormedSpace.exp (skMat x)} =
      μ (Gauge.expSet (εT k) (Metric.ball 0 ρ)) := hK
  rw [hK', hV] at hup hlo
  set vL := ReciprocityTheory.ChartRestriction.DS.volU k with hvL
  have hvL0 : 0 < vL := ReciprocityTheory.ChartRestriction.DS.volU_pos' k
  set M := Fintype.card (Low k)
  have h2M : (0 : ℝ) < 2 ^ M := by positivity

  set m := μ (Gauge.expSet (εT k) (Metric.ball 0 ρ)) with hm
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, hVt]) hup
  have e2 : ((2 : ℝ≥0∞) ^ M)⁻¹ * V = ENNReal.ofReal ((2 ^ M)⁻¹ * V.toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hVt, ENNReal.ofReal_inv_of_pos h2M,
      ENNReal.ofReal_pow (by norm_num)]; simp
  rw [e2, ← ENNReal.ofReal_mul (by positivity)] at hup
  have hup' : m.toReal ≤ (1 + η) / vL * ((2 ^ M)⁻¹ * V.toReal) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hup)

  have hlo' : (1 - η) / vL * ((2 ^ M)⁻¹ * V.toReal) ≤ m.toReal := by
    rcases le_or_gt (1 - η) 0 with hneg | hpos
    · have : (1 - η) / vL * ((2 ^ M)⁻¹ * V.toReal) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hneg hvL0.le) (by positivity)
      exact le_trans this ENNReal.toReal_nonneg
    · rw [e2, ← ENNReal.ofReal_mul (div_nonneg hpos.le hvL0.le)] at hlo
      exact (ENNReal.ofReal_le_iff_le_toReal hmt).1 hlo

  have hratio : Gauge.ratioAt (εT k) ρ = (mG Set.univ).toReal * m.toReal / V.toReal := by
    unfold Gauge.ratioAt
    congr 1
    have : mG (Gauge.expSet (εT k) (Metric.ball 0 ρ)) = mG Set.univ * m := by
      rw [hm, hμ, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 hfin, one_mul]
    rw [this, ENNReal.toReal_mul]
  have hZ : 0 ≤ (mG Set.univ).toReal := ENNReal.toReal_nonneg
  rw [hratio]
  constructor
  · rw [le_div_iff₀ hVr]
    have := mul_le_mul_of_nonneg_left hlo' hZ
    calc (mG Set.univ).toReal * (1 - η) / (vL * 2 ^ M) * V.toReal
        = (mG Set.univ).toReal * ((1 - η) / vL * ((2 ^ M)⁻¹ * V.toReal)) := by field_simp
      _ ≤ (mG Set.univ).toReal * m.toReal := this
  · rw [div_le_iff₀ hVr]
    have := mul_le_mul_of_nonneg_left hup' hZ
    calc (mG Set.univ).toReal * m.toReal ≤ (mG Set.univ).toReal * ((1 + η) / vL * ((2 ^ M)⁻¹ * V.toReal)) := this
      _ = (mG Set.univ).toReal * (1 + η) / (vL * 2 ^ M) * V.toReal := by field_simp
end Formalism.L2.SG.Pf.GV
