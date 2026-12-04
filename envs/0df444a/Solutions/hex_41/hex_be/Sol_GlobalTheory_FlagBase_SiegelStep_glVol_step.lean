-- Prove2me | solution 1 for GlobalTheory.FlagBase.SiegelStep.glVol_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:07:00.693872+00:00
-- url     : https://prove2.me/submissions/3735f4bb-f4f7-4d4d-9eda-8943fa804742

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanCovolumeFunctionStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLatticeStatement
import Definitions.hex_5a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLatticeStatement
import Definitions.hex_b4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanSumNonzeroUnfoldStatement
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeSiegelStep
import Theorems.hex_54.hex_16.Thm_GlobalTheory_FlagBase_SiegelStep_latMean_congr
import Theorems.hex_77.hex_65.Thm_GlobalTheory_FlagBase_SiegelStep_latMean_add
import Theorems.hex_27.hex_bb.Thm_GlobalTheory_FlagBase_SiegelStep_measurable_weight_mul_sum
import Theorems.hex_c9.hex_47.Thm_GlobalTheory_FlagBase_SiegelStep_measurable_gauss
import Theorems.hex_76.hex_73.Thm_GlobalTheory_FlagBase_SiegelStep_lintegral_gauss
import Theorems.hex_b7.hex_13.Thm_GlobalTheory_FlagBase_SiegelStep_poisson_ne_zero
import Theorems.hex_18.hex_1e.Thm_GlobalTheory_FlagBase_SiegelStep_lintegral_cube
import Theorems.hex_a9.hex_8a.Thm_GlobalTheory_FlagBase_SiegelStep_lintegral_diff
import Theorems.hex_30.hex_fc.Thm_GlobalTheory_FlagBase_SiegelStep_lintegral_unit
import Theorems.hex_d4.hex_0f.Thm_GlobalTheory_FlagBase_SiegelStep_weighted
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_06.Thm_GlobalTheory_FirstColumnCoord_blk_ss
import Theorems.hex_87.hex_3f.Thm_GlobalTheory_FirstColumnCoord_blk_sz
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_FirstColumnCoord_blk_zs
import Theorems.hex_1f.hex_10.Thm_GlobalTheory_FirstColumnCoord_firstColumnBlockMatrix_apply_zero_zero
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_T_lineLatticeClassMean_covolume_function
import Theorems.hex_81.hex_6c.Thm_GlobalTheory_T_lineLatticeClassMean_sum_nonzero_unfold
import Theorems.hex_2f.hex_95.Thm_GlobalTheory_T_lineLatticeClassMean_traceFormDualLattice
import Theorems.hex_5f.hex_ec.Thm_GlobalTheory_T_measurable_translatedLattice_functions
import Theorems.hex_39.hex_e8.Thm_GlobalTheory_T_translatedLatticeAtInfinity_full_covolume_dual
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_ss
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_sz
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_zs
attribute [local simp] GlobalTheory.FirstColumnCoord.firstColumnBlockMatrix_apply_zero_zero
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.SiegelStep
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.FlagBase.SiegelStep
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ j : ℕ, 2 ≤ j → glVol E (j - 1) < ⊤ → glVol E j = glVol E (j - 1) * ENNReal.ofReal (Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * (2 * j - 1)) * zetaE E j) := by
  intro E _ _ hE j hj hfin
  have hj1 : 1 ≤ j := by omega
  have m1 : Measurable ((Set.Ioi (1 : ℝ)).indicator fun t => ENNReal.ofReal (t⁻¹ - t⁻¹ ^ 2)) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  have m2 : Measurable ((Set.Ioi (1 : ℝ)).indicator fun t => ENNReal.ofReal t⁻¹) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  have m3 : Measurable ((Set.Ioo (0 : ℝ) 1).indicator fun t => ENNReal.ofReal (t ^ 2)) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioo
  have mg := measurable_gauss E j
  have e1 := GlobalTheory.T.lineLatticeClassMean_covolume_function E hE j hj1 _ m1
  have e2 := GlobalTheory.T.lineLatticeClassMean_sum_nonzero_unfold E hE j hj _ _ m2 mg
  have e3 := GlobalTheory.T.lineLatticeClassMean_sum_nonzero_unfold E hE j hj _ _ m3 mg
  have e4 := GlobalTheory.T.lineLatticeClassMean_traceFormDualLattice E hE j (fun L => (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ 2))
    (covAt E j L) * ∑' x : {x : VecInf E j // x ∈ L ∧ x ≠ 0}, ENNReal.ofReal (gaussV E j x.1))
    (measurable_weight_mul_sum E j hE _ _ m3 mg)
  have e5 := latMean_add E j hE hj1
    (F := fun L => (Set.Ioi (1 : ℝ)).indicator (fun t => ENNReal.ofReal (t⁻¹ - t⁻¹ ^ 2)) (covAt E j L))
    (G := fun L => (Set.Ioi (1 : ℝ)).indicator (fun t => ENNReal.ofReal t⁻¹) (covAt E j L) *
      ∑' x : {x : VecInf E j // x ∈ L ∧ x ≠ 0}, ENNReal.ofReal (gaussV E j x.1))
    (fun Λ hΛ => (GlobalTheory.T.measurable_translatedLattice_functions E hE j _ _ m1 mg Λ hΛ).1) (measurable_weight_mul_sum E j hE _ _ m2 mg)
  rw [e1, e2, lintegral_diff, lintegral_cube, lintegral_gauss] at e5
  rw [e3, lintegral_unit, lintegral_gauss] at e4
  rw [latMean_congr E j hj1 (G := fun L => (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ 2))
    (covAt E j (dualAt E j L)) *
      ∑' x : {x : VecInf E j // x ∈ dualAt E j L ∧ x ≠ 0}, ENNReal.ofReal (gaussV E j x.1)), e4] at e5
  · set C := glVol E (j - 1) * ENNReal.ofReal (Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * (2 * j - 1)) * zetaE E j)
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top hfin.ne ENNReal.ofReal_ne_top
    simp only [mul_one] at e5
    have e6 : glVol E j * 2⁻¹ + C * 2⁻¹ = C * 2⁻¹ + C * 2⁻¹ := by
      rw [← e5, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    have e7 := (ENNReal.add_left_inj (ENNReal.mul_ne_top hC (by simp))).1 e6
    exact (ENNReal.mul_left_inj (by simp) (by simp)).1 e7
  · intro Λ hΛ g hg
    obtain ⟨κ, hκ, H⟩ := (GlobalTheory.T.translatedLatticeAtInfinity_full_covolume_dual E hE j).1 Λ hΛ
    obtain ⟨⟨_, hL⟩, hc, hd, -⟩ := H g hg
    rw [hd]
    exact weighted (by rw [hc]; positivity) (poisson_ne_zero E j _ hL)
end GlobalTheory.FlagBase.SiegelStep
