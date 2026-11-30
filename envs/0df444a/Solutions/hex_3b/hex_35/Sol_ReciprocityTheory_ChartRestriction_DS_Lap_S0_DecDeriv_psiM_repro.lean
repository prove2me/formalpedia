-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv.psiM_repro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:50:36.045189+00:00
-- url     : https://prove2.me/submissions/be4b485c-219b-45be-a1c1-7d0c9c344c4a

import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA
import Definitions.hex_8a.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecRepro
import Definitions.hex_df.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PsiFunct
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_smul
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_73.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_psiFor
import Theorems.hex_05.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_eight_lt_of
import Theorems.hex_d3.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_inUJ_mul
import Theorems.hex_d4.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_reproducing_smooth_compact_kernel
import Theorems.hex_b5.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_stdGap_of
import Theorems.hex_bf.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_S7_ballFiniteVG
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_a0.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_contVG
import Theorems.hex_23.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_nonnegVG
import Theorems.hex_78.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_S7_polar_exists
import Theorems.hex_71.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_dec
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
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (T : S7.KType ε (lowK ε lam))
    (μ : Fin n → ℤ) (hlam : S7.IsHCParam lam) (hgap : GapAtLeast ε lam h) (hN : hNeed ε < h)
    (hq : 1 ≤ S7.q0 ε) (hμ : S7.IsMu lam μ) (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] :
    ∃ (β : Matrix (Fin n) (Fin n) ℂ → ℂ) (M : T.V →L[ℂ] T.V),
      ContDiff ℝ (⊤ : ℕ∞) β ∧ HasCompactSupport β ∧
      ∀ g ∈ UJset ε, S7.PsiM T μ g = (∫ y, β (S7.toM y) • S7.PsiM T μ (g * S7.toM y) ∂ν) * M := by
  have hstd := DecDerivA.stdGap_of hlam hgap hN
  have h8 := DecDerivA.eight_lt_of hN
  obtain ⟨hP, hcont⟩ := Base.psiFor n ε lam h T μ hlam hμ hgap hq h8
  have hh : 0 < h := by
    have : 0 ≤ 8 * (n : ℝ) * S7.q0 ε := by positivity
    linarith
  obtain ⟨β, hβ, hβc, hrep⟩ := DecDerivA.reproducing_smooth_compact_kernel hstd hP ν
  refine ⟨β, 1, hβ, hβc, fun g hg => ?_⟩
  rw [mul_one]
  have hb1 : ∀ x ∈ UJset ε, ‖S7.PsiM T μ x‖ ≤ 1 := by
    intro x hx
    obtain ⟨k, X, hX, rfl⟩ := S7.polar_exists hx
    refine (S7.psiM_dec T μ hμ hlam hgap hq k hX).trans ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε)) :=
      le_min (S7.hs_nonnegVG X) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith
  have hFc : Continuous (fun y : S7.UJ ε => β (S7.toM y) • S7.PsiM T μ (g * S7.toM y)) :=
    (hβ.continuous.comp (S7.continuous_toM ε)).smul
      (hcont.comp_continuous (continuous_const.mul (S7.continuous_toM ε))
        (fun y => DecDerivA.inUJ_mul hg y.2))
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖β x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hβ.continuous.norm.bddAbove_range_of_hasCompactSupport hβc.norm
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨R0, hR0⟩ : ∃ R0, ∀ x ∈ tsupport β, S7.hs x ≤ R0 := by
    obtain ⟨R0, hR0⟩ := (hβc.isCompact.image_of_continuousOn S7.hs_contVG.continuousOn).bddAbove
    exact ⟨R0, fun x hx => hR0 ⟨x, hx, rfl⟩⟩
  set S : Set (S7.UJ ε) := {y | S7.hs (S7.toM y) ≤ R0} with hSdef
  have hSm : MeasurableSet S :=
    (isClosed_le (S7.hs_contVG.comp (S7.continuous_toM ε)) continuous_const).measurableSet
  have hSf : ν S < ⊤ := S7.ballFiniteVG ε ν _
  have hFi : Integrable (fun y : S7.UJ ε => β (S7.toM y) • S7.PsiM T μ (g * S7.toM y)) ν := by
    refine Integrable.mono' ((integrable_indicator_iff hSm).2 (integrableOn_const (C := B) hSf.ne))
      hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : S7.toM y ∈ tsupport β
    · rw [Set.indicator_of_mem (show y ∈ S from hR0 _ hy), norm_smul]
      calc ‖β (S7.toM y)‖ * ‖S7.PsiM T μ (g * S7.toM y)‖ ≤ B * 1 :=
            mul_le_mul (hB _) (hb1 _ (DecDerivA.inUJ_mul hg y.2)) (norm_nonneg _) hB0
        _ = B := mul_one B
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hB0) y
  refine ContinuousLinearMap.ext fun v₁ => ext_inner_left ℂ fun v₂ => ?_
  rw [hrep g hg v₁ v₂, ContinuousLinearMap.integral_apply hFi v₁,
    ← integral_inner (hFi.apply_continuousLinearMap v₁) v₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [_root_.smul_apply, inner_smul_right]
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
