-- Prove2me | solution 1 for GlobalTheory.GaugeVolFixer.gaugeVolUk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:40.569925+00:00
-- url     : https://prove2.me/submissions/283391d8-cdab-409b-bdb6-a88aea42ba9e

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
import Theorems.hex_4d.hex_c7.Thm_GlobalTheory_GaugeVolFixer_iota_mul
import Theorems.hex_f7.hex_fd.Thm_GlobalTheory_GaugeVolFixer_isMatGroup_SW
import Theorems.hex_8f.hex_d3.Thm_GlobalTheory_GaugeVolFixer_vol_ball_eq
import Theorems.hex_e4.hex_40.Thm_GlobalTheory_GaugeVolFixer_iM_memb
import Theorems.hex_b0.hex_7e.Thm_GlobalTheory_GaugeVolFixer_preimage_expBall
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_MatHaar_haar_unique_locFinite_openPos
import Theorems.hex_75.hex_b8.Thm_GlobalTheory_MatHaar_lmulQ_cont
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
import Theorems.hex_05.hex_0d.Thm_GlobalTheory_UnitaryVolume_exists_prob_haar
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_UnitaryVolume_hasDens_unitary
import Theorems.hex_c1.hex_86.Thm_GlobalTheory_UnitaryVolume_isCompact_UH_one
import Theorems.hex_6c.hex_db.Thm_GlobalTheory_UnitaryVolume_isMatGroup_UH_one
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Tube.blk_cc
attribute [local simp] GlobalTheory.Tube.blk_cl
attribute [local simp] GlobalTheory.Tube.blk_lc
attribute [local simp] GlobalTheory.Tube.blk_ll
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
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}
namespace GlobalTheory.GaugeVolFixer
theorem _root_.solution : W.GaugeVolUk := by
  intro k r ν hν
  obtain ⟨μ₀, hμ₀, h₀⟩ := GlobalTheory.UnitaryVolume.exists_prob_haar (GlobalTheory.UnitaryVolume.isMatGroup_UH_one k)
    (GlobalTheory.UnitaryVolume.isCompact_UH_one k)
  have hD : Tendsto (fun ρ : ℝ => μ₀ (eS k ρ) / volume (Metric.ball (0 : lieE (U1 k)) ρ)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (volU k)⁻¹)) := GlobalTheory.UnitaryVolume.hasDens_unitary k μ₀ hμ₀ h₀
  have hvpos : 0 < volU k := Finset.prod_pos fun i _ => by have := Real.pi_pos; positivity
  set ν0 : Measure (Mt k r) := ENNReal.ofReal (volU k) • μ₀.map (iM k r) with hν0def
  have hν0 : ∀ s, ν0 s = ENNReal.ofReal (volU k) * μ₀ (iM k r ⁻¹' s) := fun s => by
    rw [hν0def, Measure.smul_apply, smul_eq_mul, iM_memb.map_apply]
  have hu0 : ν0 Set.univ = ENNReal.ofReal (volU k) := by rw [hν0, Set.preimage_univ, h₀, mul_one]
  have hfin : IsFiniteMeasure ν0 := ⟨by rw [hu0]; exact ENNReal.ofReal_lt_top⟩
  have hH : PI.IsHaarOnM (SW k r) ν0 := by
    refine ⟨inferInstance, fun h => ?_, ?_, fun s hs => ?_⟩
    · have := hu0
      rw [h, Measure.coe_zero, Pi.zero_apply] at this
      exact (ENNReal.ofReal_pos.2 hvpos).ne' this.symm
    · rw [hν0]
      have : μ₀ (iM k r ⁻¹' {x | Matrix.of x ∉ SW k r}) = 0 :=
        measure_mono_null (fun x hx => fun hx' => hx (iota_mem hx')) hμ₀.2.2.1
      rw [this, mul_zero]
    · have hb := blk_unitary hs
      have hcomp : PI.lmulQ s ∘ iM k r = iM k r ∘ PI.lmulQ (blk s) := by
        funext x
        show s * iota (r := r) (Matrix.of x) = iota (r := r) (blk s * Matrix.of x)
        rw [iota_mul, ← eq_iota_blk (out_SW hs)]
      rw [hν0def, Measure.map_smul, Measure.map_map (GlobalTheory.MatHaar.lmulQ_cont s).measurable iM_memb.measurable, hcomp,
        ← Measure.map_map iM_memb.measurable (GlobalTheory.MatHaar.lmulQ_cont (blk s)).measurable, hμ₀.2.2.2 _ hb]
  have hr0 : Tendsto (fun ρ : ℝ => (ν0 (expBall (k := k) (r := r) (SW k r) ρ)).toReal / sVol k r (SW k r) ρ)
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hD).const_mul (volU k)
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 hvpos.le), mul_inv_cancel₀ hvpos.ne'] at h1
    refine h1.congr fun ρ => ?_
    simp only [Function.comp, sVol]
    rw [hν0, preimage_expBall, vol_ball_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hvpos.le, ENNReal.toReal_div,
      mul_div_assoc]
  obtain ⟨huniq, -, -⟩ := GlobalTheory.MatHaar.haar_unique_locFinite_openPos _ (SW k r) ν0 isMatGroup_SW hH
  obtain ⟨c, hc0, hct, hνc⟩ := huniq ν hν.1
  have hlimc : Tendsto (fun ρ : ℝ => (ν (expBall (k := k) (r := r) (SW k r) ρ)).toReal / sVol k r (SW k r) ρ)
      (𝓝[>] 0) (𝓝 (c.toReal * 1)) := by
    refine (hr0.const_mul c.toReal).congr fun ρ => ?_
    simp only [hνc, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, mul_div_assoc]
  have hc1 : c.toReal * 1 = 1 := tendsto_nhds_unique hlimc hν.2
  have hc : c = 1 := by
    rw [mul_one] at hc1
    rw [← ENNReal.ofReal_toReal hct.ne, hc1, ENNReal.ofReal_one]
  rw [hνc, hc, one_smul, hu0]
end GlobalTheory.GaugeVolFixer
