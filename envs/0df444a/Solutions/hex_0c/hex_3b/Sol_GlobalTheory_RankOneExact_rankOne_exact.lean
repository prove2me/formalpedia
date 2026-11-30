-- Prove2me | solution 1 for GlobalTheory.RankOneExact.rankOne_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:55:35.41895+00:00
-- url     : https://prove2.me/submissions/049a9f8b-8576-41a6-b9a6-a9122df5f807

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptoticStatement
import Definitions.hex_5b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbabilityStatement
import Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstant
import Theorems.hex_8b.hex_e9.Thm_GlobalTheory_RankOneExact_embA_memb
import Theorems.hex_84.hex_8b.Thm_GlobalTheory_RankOneExact_hasDens_comap
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_RankOneExact_map_comap_embA
import Theorems.hex_3b.hex_7e.Thm_GlobalTheory_RankOneExact_isHaar_comap
import Theorems.hex_c1.hex_99.Thm_GlobalTheory_RankOneExact_exists_prob
import Theorems.hex_88.hex_5e.Thm_GlobalTheory_RankOneExact_shell_meas
import Theorems.hex_89.hex_b4.Thm_GlobalTheory_RankOneExact_shell_rhs
import Theorems.hex_63.hex_8d.Thm_GlobalTheory_RankOneExact_shell_lhs
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_RankOneExact_volUn_pos
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_0f.hex_73.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_wI
import Theorems.hex_9d.hex_0f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_wI
import Theorems.hex_98.hex_44.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_shell_meas
import Theorems.hex_eb.hex_a1.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_haar_exists
import Theorems.hex_81.hex_9c.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_subgroup_closed
import Theorems.hex_0e.hex_dd.Thm_Formalism_FourierDecayAlt_P_rank_one_integration_formula
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_HaarNotions_isHaarOn_iff
import Theorems.hex_4a.hex_db.Thm_GlobalTheory_HaarNotions_isHaarOn_iff_groups
import Theorems.hex_77.hex_1c.Thm_GlobalTheory_T_haar_volume_thin_tube_unitary_product_asymptotic
import Theorems.hex_1d.hex_ae.Thm_GlobalTheory_T_hasDensityAtIdentity_unitaryGroup_probability
import Theorems.hex_3e.hex_34.Thm_GlobalTheory_TubeDeriv_Jet_congr
import Theorems.hex_42.hex_69.Thm_GlobalTheory_Tube_blk_cc
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_Tube_blk_cl
import Theorems.hex_71.hex_68.Thm_GlobalTheory_Tube_blk_lc
import Theorems.hex_09.hex_aa.Thm_GlobalTheory_Tube_blk_ll
import Theorems.hex_f7.hex_78.Thm_GlobalTheory_UnitaryVolume_volUn_pos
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RankOneExact
open Formalism.FourierDecayAlt.B2 (embWb UWb zWeight)
open Formalism.FourierDecayAlt.P.RankOneEmbeddings.Wb
variable {k r : ℕ}
namespace GlobalTheory.RankOneExact
theorem _root_.solution : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (μb μW μW' : Measure (Mt k r)) (cb : ℝ), 1 ≤ k → inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → IsSection k r z z' μsec → 0 < cb → IsHaarOn (Formalism.FourierDecayAlt.B2.UWb k r) μb → HasDens (Formalism.FourierDecayAlt.B2.UWb k r) μb (ENNReal.ofReal cb) → IsHaarOn (UWset k r z) μW → μW Set.univ = 1 → IsHaarOn (UWset k r z') μW' → μW' Set.univ = 1 → ∀ f : Mt k r → ℝ≥0∞, Measurable f → ∫⁻ m, f m ∂μb = ENNReal.ofReal (cb * 2 * volUn k ^ 2 / volUn (k - 1) / (Tz k r z * Tz k r z') ^ k) * ∫⁻ ζ : ℂ, ENNReal.ofReal (Formalism.FourierDecayAlt.B2.zWeight k (Tz k r z) (Tz k r z') ζ) * ∫⁻ p : Mt k r × Mt k r, f ((Matrix.of p.1)⁻¹ * Formalism.FourierDecayAlt.B2.embWb k r (μsec ζ) * Matrix.of p.2) ∂(μW.prod μW') := by
  intro k r z z' μsec μb μW μW' cb hk hz hz' hT hT' hsec hcb hb hd hW h1 hW' h1'
  have hbB : Formalism.FourierDecayAlt.B.IsHaarOn (UWb k r) μb :=
    (GlobalTheory.HaarNotions.isHaarOn_iff (Formalism.FourierDecayAlt.P.opposite_weyl_subgroup_closed k r) (Formalism.FourierDecayAlt.P.opposite_weyl_haar_exists k r) μb).1 hb
  have hWB := (((GlobalTheory.HaarNotions.isHaarOn_iff_groups k r μW).2.2 z hz hT hk).1 hW)
  have hWB' := (((GlobalTheory.HaarNotions.isHaarOn_iff_groups k r μW').2.2 z' hz' hT' hk).1 hW')
  obtain ⟨C, -, hC⟩ := Formalism.FourierDecayAlt.P.rank_one_integration_formula k r z z' μsec μb μW μW' hk hz hz' hT hT' hsec hbB hWB hWB'
  suffices hc : (C : ℝ≥0∞) = ENNReal.ofReal (cb * 2 * volUn k ^ 2 / volUn (k - 1) / (Tz k r z * Tz k r z') ^ k) by
    rw [← hc]; exact hC
  obtain ⟨μ₀, hμ₀, hμ₀1⟩ := exists_prob k
  have hH : (Matrix.diagonal fun j : Fin (k + 1) => if j = Fin.last k then (((-1 : ℝ)) : ℂ) else 1) = Hb k := by
    simp [Hb]
  have hv := volUn_pos k
  have ht := GlobalTheory.T.haar_volume_thin_tube_unitary_product_asymptotic k (-1) hk (Or.inr rfl) (μb.comap (embA k r)) μ₀ cb (volUn k)⁻¹ hcb (inv_pos.2 hv)
    (by rw [hH]; exact isHaar_comap hb) (by rw [hH]; exact hasDens_comap hd) hμ₀ hμ₀1 (GlobalTheory.T.hasDensityAtIdentity_unitaryGroup_probability k μ₀ hμ₀ hμ₀1)
  have hTT := mul_pos hT hT'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (μb.comap (embA k r)) {g | |‖g (Fin.last k) (Fin.last k)‖ ^ 2 - 1| ≤ t} / ENNReal.ofReal (t ^ k) =
        ENNReal.ofReal (C * (Real.pi * (Tz k r z * Tz k r z') ^ k / k)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht0 : 0 < t := ht0
    have e1 : (μb.comap (embA k r)) {g | |‖g (Fin.last k) (Fin.last k)‖ ^ 2 - 1| ≤ t} =
        μb {m | |‖m (wI k r (Fin.last k)) (wI k r (Fin.last k))‖ ^ 2 - 1| ≤ t} := by
      conv_rhs => rw [← map_comap_embA hb.2.2.1, embA_memb.map_apply]
      congr 1
      ext g
      have : embA k r g (wI k r (Fin.last k)) (wI k r (Fin.last k)) = g (Fin.last k) (Fin.last k) :=
        emb_wI (Matrix.of g) _ _
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
    have e2 := hC _ (measurable_one.indicator (shell_meas z z' (Tz k r z * Tz k r z' * t)))
    rw [lintegral_indicator_one (shell_meas _ _ _),
      shell_rhs hk hz hz' hT hT' hsec hW h1 hW' h1' (by positivity), shell_lhs hz hz' hT hT' hbB] at e2
    rw [e1, e2, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    rw [mul_pow]
    field_simp
  have hl := tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hl
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hv1 : volUn (j + 1) = volUn j * ((2 * Real.pi) ^ (j + 1) / (j.factorial : ℝ)) := Finset.prod_range_succ _ _
  have hv0 := volUn_pos j
  have hpi := Real.pi_pos
  have hf : (0 : ℝ) < j.factorial := by positivity
  have hC' : (C : ℝ) = (cb / (volUn (j + 1))⁻¹ * (2 * Real.pi) ^ (j + 1 + 1) / ((j + 1).factorial : ℝ)) /
      (Real.pi * (Tz (j + 1) r z * Tz (j + 1) r z') ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) := by
    rw [hl]; field_simp
  rw [hC', Nat.add_sub_cancel, sq, Nat.factorial_succ]
  nth_rewrite 3 [hv1]
  push_cast
  field_simp
  ring
end GlobalTheory.RankOneExact
