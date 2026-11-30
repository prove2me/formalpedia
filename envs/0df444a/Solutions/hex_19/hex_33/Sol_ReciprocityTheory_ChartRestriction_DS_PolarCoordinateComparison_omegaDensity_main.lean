-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.omegaDensity_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:24:58.748663+00:00
-- url     : https://prove2.me/submissions/17c9dfd8-eb7a-4aea-afe2-20af85f1d8ed

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Theorems.hex_74.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_map_iso_apply
import Theorems.hex_e0.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_toM_preimage_exp_ball_eq_upqT_exp_ball
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_volU_pos
import Theorems.hex_8a.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_continuous_uToLie
import Theorems.hex_f8.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_isOpen_ballU
import Theorems.hex_23.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_norm_lt_of_mem
import Theorems.hex_e8.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_zero_mem_B
import Theorems.hex_4e.hex_b0.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_cOmega_pos__257f644652a3
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c1.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_isOmegaLeb_uToLie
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
theorem _root_.solution (μ : Measure (Formalism.BasicNotions.UpqT N 0)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    Formalism.BasicNotions.OmegaDensity μ (ENNReal.ofReal (1 / (2 ^ (N * (N - 1) / 2) * volU N))) := by
  have hH : (μ.map (iso N)).IsHaarMeasure := (iso N).isHaarMeasure_map μ (continuous_iso N) (continuous_iso_symm N)
  have hP : IsProbabilityMeasure (μ.map (iso N)) :=
    Measure.isProbabilityMeasure_map (continuous_iso N).measurable.aemeasurable
  refine ⟨_, isOmegaLeb_uToLie, ?_⟩
  have hκ : (0 : ℝ) < 2 ^ (N * (N - 1) / 2) := by positivity
  have hV : 0 < volU N := volU_pos N
  have hcpos := cOmega_pos' N
  rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
  intro ε hε
  obtain ⟨e, he0, he1, he2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have he : 0 < e := ENNReal.ofReal_pos.1 he1
  obtain ⟨δ, hδ, hB⟩ := volU_density (μ.map (iso N)) (e / (1 / (2 ^ (N * (N - 1) / 2) * volU N)))
    (div_pos he hcpos)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hBo : IsOpen (uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r) := (isOpen_ballU N r).preimage (continuous_uToLie N)
  have hBn : ∀ x ∈ uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r, ‖x‖ < δ :=
    fun x hx => (norm_lt_of_mem x r hr.1 hx).trans hr.2
  have hB0 : volume (uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r) ≠ 0 :=
    (hBo.measure_pos volume ⟨0, zero_mem_B r hr.1⟩).ne'
  have hBt : volume (uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => mem_ball_zero_iff.2 (norm_lt_of_mem x r hr.1 hx))
      measure_ball_lt_top)
  have hnum : μ {g | ∃ X ∈ Formalism.BasicNotions.ballU N 0 r, Formalism.BasicNotions.UpqT.mat g =
        NormedSpace.exp (X : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ)} =
      μ.map (iso N) {k : UNgrp N | ∃ x ∈ uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r, toM k = NormedSpace.exp (skMat x)} := by
    rw [map_iso_apply, toM_preimage_exp_ball_eq_upqT_exp_ball]
  have hden : (ENNReal.ofReal (2 ^ (N * (N - 1) / 2)) • Measure.map (uToLie (N := N)) volume)
      (Formalism.BasicNotions.ballU N 0 r) = ENNReal.ofReal (2 ^ (N * (N - 1) / 2)) * volume (uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r) := by
    rw [Measure.smul_apply, Measure.map_apply (continuous_uToLie N).measurable (isOpen_ballU N r).measurableSet,
      smul_eq_mul]
  obtain ⟨hup, hlo⟩ := hB _ hBo.measurableSet hBn
  simp only [Set.mem_Icc]
  rw [hnum, hden]
  have hκ0 : ENNReal.ofReal (2 ^ (N * (N - 1) / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  constructor
  · calc ENNReal.ofReal (1 / (2 ^ (N * (N - 1) / 2) * volU N)) - ε
        ≤ ENNReal.ofReal (1 / (2 ^ (N * (N - 1) / 2) * volU N)) - ENNReal.ofReal e := tsub_le_tsub_left he2.le _
      _ = ENNReal.ofReal (1 / (2 ^ (N * (N - 1) / 2) * volU N) - e) := (ENNReal.ofReal_sub _ he.le).symm
      _ ≤ _ := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hκ0 hB0))
          (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt))]
        refine le_trans (le_of_eq ?_) hlo
        rw [← mul_assoc, ← ENNReal.ofReal_mul' hκ.le]
        congr 2
        field_simp
  · calc _ ≤ ENNReal.ofReal (1 / (2 ^ (N * (N - 1) / 2) * volU N) + e) := by
          refine ENNReal.div_le_of_le_mul (le_trans hup (le_of_eq ?_))
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
      _ = ENNReal.ofReal (1 / (2 ^ (N * (N - 1) / 2) * volU N)) + ENNReal.ofReal e :=
          ENNReal.ofReal_add hcpos.le he.le
      _ ≤ _ := by gcongr
end ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
