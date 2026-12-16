-- Prove2me | solution 1 for GlobalTheory.integral_mul_cpow_of_rapid_decay_entire
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:59.247483+00:00
-- url     : https://prove2.me/submissions/95843198-707e-4adc-9d66-cfae243cbf30

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOne
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_86.hex_0a.Thm_GlobalTheory_CuspQuot_IsTest_mul
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_EisCont_Dominated_const_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_JSW_IsTestInf_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_47.hex_53.Thm_GlobalTheory_MeanDual_Carries_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_a0.hex_3c.Thm_GlobalTheory_OrbitTerm_FixesFirst_mul
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_72.hex_00.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_hasDerivAt
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cb.hex_37.Thm_GlobalTheory_RapidDecayReal_key
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (δ : X → ℝ) (F : X → ℂ), Measurable δ →
      (∀ᵐ x ∂ν, 0 < δ x ∧ δ x ≤ 1) → Integrable δ ν → AEStronglyMeasurable F ν →
      (∀ K : ℕ, ∃ C : ℝ, ∀ᵐ x ∂ν, ‖F x‖ ≤ C * δ x ^ K) →
      (∀ s : ℂ, Integrable (fun x => F x * (δ x : ℂ) ^ s) ν) ∧
        Differentiable ℂ fun s : ℂ => ∫ x, F x * (δ x : ℂ) ^ s ∂ν := by
  intro X _ ν δ F hδm hδ hδi hF hdec
  have key : ∀ t : ℝ, ∃ C : ℝ, ∀ᵐ x ∂ν, ‖F x‖ * δ x ^ t ≤ C * δ x := by
    intro t
    obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - t ≤ K := exists_nat_ge (1 - t)
    obtain ⟨C, hC⟩ := hdec K
    refine ⟨C, ?_⟩
    filter_upwards [hC, hδ] with x hx hx'
    obtain ⟨h0, h1⟩ := hx'
    have hpK : 0 < δ x ^ K := pow_pos h0 K
    have hC0 : 0 ≤ C := by
      by_contra hc
      push_neg at hc
      have := mul_neg_of_neg_of_pos hc hpK
      linarith [norm_nonneg (F x)]
    have hpt : 0 ≤ δ x ^ t := Real.rpow_nonneg h0.le t
    calc ‖F x‖ * δ x ^ t ≤ C * δ x ^ K * δ x ^ t := mul_le_mul_of_nonneg_right hx hpt
      _ = C * δ x ^ ((K : ℝ) + t) := by rw [Real.rpow_add h0, Real.rpow_natCast]; ring
      _ ≤ C * δ x ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)) hC0
      _ = C * δ x := by rw [Real.rpow_one]
  have hcm : ∀ s : ℂ, Measurable fun x => (δ x : ℂ) ^ s :=
    fun s => (Complex.measurable_ofReal.comp hδm).pow_const s
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x => F x * (δ x : ℂ) ^ s) ν :=
    fun s => hF.mul (hcm s).aestronglyMeasurable
  have hint : ∀ s : ℂ, Integrable (fun x => F x * (δ x : ℂ) ^ s) ν := by
    intro s
    obtain ⟨C, hC⟩ := key s.re
    refine Integrable.mono' (hδi.const_mul C) (hmeas s) ?_
    filter_upwards [hC, hδ] with x hx hx'
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx'.1]
    exact hx
  refine ⟨hint, fun s₀ => ?_⟩
  obtain ⟨C, hC⟩ := key (s₀.re - 2)
  have hF'm : AEStronglyMeasurable
      (fun x => F x * ((δ x : ℂ) ^ s₀ * Complex.log (δ x))) ν :=
    hF.mul ((hcm s₀).mul (Complex.measurable_log.comp
      (Complex.measurable_ofReal.comp hδm))).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := s₀)
    (F := fun s x => F x * (δ x : ℂ) ^ s)
    (F' := fun s x => F x * ((δ x : ℂ) ^ s * Complex.log (δ x)))
    (bound := fun x => C * δ x) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas) (hint s₀) hF'm ?_ (hδi.const_mul C) ?_
  · exact hd.2.differentiableAt
  · filter_upwards [hC, hδ] with x hx hx'
    obtain ⟨h0, h1⟩ := hx'
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre : s₀.re - 1 ≤ s.re := by
      have h := Complex.abs_re_le_norm (s - s₀)
      rw [Complex.sub_re] at h
      linarith [neg_abs_le (s.re - s₀.re)]
    have hlog : ‖Complex.log (δ x)‖ = |Real.log (δ x)| := by
      rw [← Complex.ofReal_log h0.le, Complex.norm_real, Real.norm_eq_abs]
    have hl := Real.abs_log_mul_self_lt (δ x) h0 h1
    rw [abs_mul, abs_of_pos h0] at hl
    have e1 : δ x ^ s.re ≤ δ x ^ (s₀.re - 1) := Real.rpow_le_rpow_of_exponent_ge h0 h1 hre
    have e2 : δ x ^ (s₀.re - 1) = δ x ^ (s₀.re - 2) * δ x := by
      rw [← Real.rpow_add_one h0.ne']; ring_nf
    have hp2 : 0 ≤ δ x ^ (s₀.re - 2) := Real.rpow_nonneg h0.le _
    have e3 : δ x ^ s.re * |Real.log (δ x)| ≤ δ x ^ (s₀.re - 2) := by
      calc δ x ^ s.re * |Real.log (δ x)| ≤ δ x ^ (s₀.re - 1) * |Real.log (δ x)| :=
            mul_le_mul_of_nonneg_right e1 (abs_nonneg _)
        _ = δ x ^ (s₀.re - 2) * (|Real.log (δ x)| * δ x) := by rw [e2]; ring
        _ ≤ δ x ^ (s₀.re - 2) * 1 := mul_le_mul_of_nonneg_left hl.le hp2
        _ = δ x ^ (s₀.re - 2) := mul_one _
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hlog]
    calc ‖F x‖ * (δ x ^ s.re * |Real.log (δ x)|) ≤ ‖F x‖ * δ x ^ (s₀.re - 2) :=
          mul_le_mul_of_nonneg_left e3 (norm_nonneg _)
      _ ≤ C * δ x := hx
  · filter_upwards [hδ] with x hx' s _
    exact ((Complex.hasStrictDerivAt_const_cpow (x := (δ x : ℂ)) (y := s)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx'.1.ne'))).hasDerivAt).const_mul (F x)
end GlobalTheory
