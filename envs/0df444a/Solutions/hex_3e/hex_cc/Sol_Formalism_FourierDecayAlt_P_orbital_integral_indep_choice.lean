-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.orbital_integral_indep_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:23:14.96114+00:00
-- url     : https://prove2.me/submissions/1a4ce07d-876a-4244-9bcb-8b507f817e88

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_e3.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_N
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_46.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_closedR
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_7e.hex_7d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_mem
import Theorems.hex_8d.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_contT
import Theorems.hex_cf.hex_b8.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sfSS
import Theorems.hex_62.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_inSS
import Theorems.hex_7d.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_mp_act
import Theorems.hex_b3.hex_0f.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_act_act
import Theorems.hex_91.hex_88.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_integrand_act
import Theorems.hex_a6.hex_b3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_fub
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_b0.hex_fb.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ce.hex_c4.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_ae_mem
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_46.hex_ff.Thm_QnRdSkewW_ae_mem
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open MeasureTheory Filter Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Dx2.OrbJ
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.D.OrbJIndep := by
  intro k r Wp Wq _ _ _ _ D γ μR hrel hR F θ θ' hθ hθ' hi hi'
  by_cases hE : CompleteSpace (Wq →L[ℂ] Wp)
  swap
  · simp only [integral, dif_neg hE]
  have : SigmaFinite μR := sigmaF hR
  have := sfSS D
  have hγ := isUnit_of_G hrel.1
  obtain ⟨-, E1⟩ := fub D γ μR (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand D γ F p) hi θ' hθ'
  obtain ⟨I2, E2⟩ := fub D γ μR (fun p => θ' p • Formalism.FourierDecayAlt.D.orbIntegrand D γ F p) hi' θ hθ
  rw [E1, E2]
  have hinv : μR.map Formalism.FourierDecayAlt.B2.invM = μR :=
    Formalism.FourierDecayAlt.P.haar_measure_inversion k r _ μR (closedR hγ) hR
  have haem : AEMeasurable Formalism.FourierDecayAlt.B2.invM μR := by
    by_contra h
    have h0 := Measure.map_of_not_aemeasurable h
    rw [hinv] at h0
    exact hR.ne_zero h0
  have H'm : AEStronglyMeasurable (fun x : Mt k r => ∫ q, θ (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of x) q) •
      (θ' q • Formalism.FourierDecayAlt.D.orbIntegrand D γ F q) ∂D.μSS) μR :=
    I2.integral_prod_right.aestronglyMeasurable
  have hpt : ∀ᵐ x ∂μR, (∫ p, θ' (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of x) p) •
      (θ p • Formalism.FourierDecayAlt.D.orbIntegrand D γ F p) ∂D.μSS) =
      ∫ q, θ (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of (Formalism.FourierDecayAlt.B2.invM x)) q) •
        (θ' q • Formalism.FourierDecayAlt.D.orbIntegrand D γ F q) ∂D.μSS := by
    filter_upwards [ae_mem hR] with x hx
    have hmp := mp_act D γ hx
    have hρu : IsUnit (Matrix.of x : Formalism.FourierDecayAlt.B.Mat k r).det := isUnit_of_N hx.1
    have hKm : AEStronglyMeasurable (fun q => θ (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of (Formalism.FourierDecayAlt.B2.invM x)) q) •
        (θ' q • Formalism.FourierDecayAlt.D.orbIntegrand D γ F q)) (Measure.map (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of x)) D.μSS) := by
      rw [hmp.map_eq]
      exact (hθ.1.comp (((contT γ).comp (continuous_id.prodMk continuous_const)).measurable)).aestronglyMeasurable.smul
        hi'.aestronglyMeasurable
    have hmap := integral_map hmp.measurable.aemeasurable hKm
    rw [hmp.map_eq] at hmap
    rw [hmap]
    apply integral_congr_ae
    filter_upwards [ae_inSS D] with p hp
    have hc : Formalism.FourierDecayAlt.C6.actR γ (Matrix.of (Formalism.FourierDecayAlt.B2.invM x)) (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of x) p) = p :=
      act_act γ hγ hρu p
    rw [hc, integrand_act D γ F hrel hx p hp.2.1 hp.2.2.2]
    exact smul_comm _ _ _
  calc ∫ x, ∫ p, θ' (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of x) p) • (θ p • Formalism.FourierDecayAlt.D.orbIntegrand D γ F p) ∂D.μSS ∂μR
      = ∫ x, (fun y : Mt k r => ∫ q, θ (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of y) q) •
          (θ' q • Formalism.FourierDecayAlt.D.orbIntegrand D γ F q) ∂D.μSS) (Formalism.FourierDecayAlt.B2.invM x) ∂μR := integral_congr_ae hpt
    _ = ∫ y, ∫ q, θ (Formalism.FourierDecayAlt.C6.actR γ (Matrix.of y) q) •
          (θ' q • Formalism.FourierDecayAlt.D.orbIntegrand D γ F q) ∂D.μSS ∂(μR.map Formalism.FourierDecayAlt.B2.invM) :=
        (integral_map haem (by rw [hinv]; exact H'm)).symm
    _ = _ := by rw [hinv]
end Formalism.FourierDecayAlt.P
