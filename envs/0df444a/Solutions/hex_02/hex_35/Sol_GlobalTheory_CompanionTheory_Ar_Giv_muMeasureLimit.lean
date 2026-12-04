-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.muMeasureLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:08:13.548767+00:00
-- url     : https://prove2.me/submissions/3b04131e-4675-489b-bb72-92f6c4d6a40f

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHolds
import Theorems.hex_9e.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_mInt_zero
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_core
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_T_cuspWeight_factors_through_measurable_log_bounded
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_cf.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_zero_c06f5e0ea9e1
import Theorems.hex_40.hex_40.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_5d.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ptsIntegral_div_two_b0ddb4bb1fda
import Theorems.hex_f6.hex_3f.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_zero
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1d.hex_94.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : GroundTheory.Heights₂.Heights.LowerBoundFree.MuMeasureLimit.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B _ _
  classical
  by_cases hΨ : ∃ Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ), IsGoodProj (mCoordIdeal D.y) Q
  swap
  · have h0 : ∀ (φ : Fin D.n → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ),
        ptsIntegral (e := D.n) (mCoordIdeal D.y) φ g = 0 := fun φ g => by
      unfold ptsIntegral
      rw [dif_neg hΨ]
    have hd : degMu X.H = 0 := h0 _ _
    have hg : ∀ t, geomDeg (mCoordIdeal D.y) (muReg X.H X.S B t) D.n = 0 := fun t => h0 _ _
    refine ⟨?_, ?_⟩
    · simp only [h0, hd, mul_zero, zero_div]
      exact tendsto_const_nhds
    · simp only [hg, hd]
      exact tendsto_const_nhds
  · have hat : ∀ (φ : Fin D.n → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ),
        ptsIntegral (e := D.n) (mCoordIdeal D.y) φ g =
          ptsIntegralAt (mCoordIdeal D.y) hΨ.choose φ g := fun φ g => by
      unfold ptsIntegral
      rw [dif_pos hΨ]
    obtain ⟨G, Cg, hm, hb, hG⟩ := GlobalTheory.T.cuspWeight_factors_through_measurable_log_bounded II Ψ K ι Ω E D O Lt X
    have hCg : ∀ x ∈ X.S.R.Yo, |G x / 2| ≤ |Cg| + |Cg| * Real.log (X.S.R.r x) := by
      intro x hx
      have hL : 0 ≤ Real.log (X.S.R.r x) := Real.log_nonneg (X.S.R.one_le_r x hx)
      have h1 := hb x hx
      have h2 : Cg * Real.log (X.S.R.r x) ≤ |Cg| * Real.log (X.S.R.r x) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hL
      have h3 := le_abs_self Cg
      have h4 := abs_nonneg (G x)
      have h5 : 0 ≤ |Cg| * Real.log (X.S.R.r x) := mul_nonneg (abs_nonneg _) hL
      rw [abs_div, abs_two]
      linarith
    have hm2 : @Measurable X.M.Xc ℝ (borel X.M.Xc) _ (X.S.R.Yo.indicator fun x => G x / 2) := by
      have : (X.S.R.Yo.indicator fun x => G x / 2) = fun x => X.S.R.Yo.indicator G x / 2 := by
        funext x
        by_cases hx : x ∈ X.S.R.Yo <;> simp [hx]
      rw [this]
      letI : MeasurableSpace X.M.Xc := borel X.M.Xc
      exact hm.div_const 2
    have hm1 : @Measurable X.M.Xc ℝ (borel X.M.Xc) _ (X.S.R.Yo.indicator fun _ => (1 : ℝ)) := by
      letI : MeasurableSpace X.M.Xc := borel X.M.Xc
      haveI : BorelSpace X.M.Xc := ⟨rfl⟩
      exact measurable_const.indicator (GlobalTheory.T.regular_chart_data_properties D.n X.M.Xc X.M.atlas X.S.R).1.measurableSet
    obtain ⟨-, cU, tU, hnull, hdens⟩ := core X B hΨ.choose hΨ.choose_spec (fun z => X.Cd.cuspWeight z / 2)
      (fun x => G x / 2) |Cg| hm2 hCg (fun z hz hY => by rw [hG z hz hY])
    obtain ⟨hI1, c1, t1, -, -⟩ := core X B hΨ.choose hΨ.choose_spec (fun _ => 1) (fun _ => 1) 1 hm1
      (fun x hx => by
        have hL : 0 ≤ Real.log (X.S.R.r x) := Real.log_nonneg (X.S.R.one_le_r x hx)
        simp only [abs_one, one_mul]
        linarith) (fun _ _ _ => rfl)
    have hdeg : degMu X.H = mInt X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) fun _ => 1 := by
      show ptsIntegral (e := D.n) (mCoordIdeal D.y) _ _ = _
      rw [hat]
      exact c1
    have hhalf : meanU X.H X.Cd * degMu X.H / 2 =
        mInt X.M.atlas (fun _ : Fin D.n => X.S.R.th + LocPot.ofFun X.S.R.ph) fun x => G x / 2 := by
      by_cases hd : degMu X.H = 0
      · rw [hd, mul_zero, zero_div]
        exact (mInt_zero _ _ _ _ hnull hdens hI1 (hdeg ▸ hd)).symm
      · have h2 := ptsIntegral_div_two (e := D.n) (mCoordIdeal D.y) (fun _ => phMu X.H) X.Cd.cuspWeight
        unfold meanU
        rw [div_mul_cancel₀ _ hd, ← h2, hat]
        exact cU
    refine ⟨?_, ?_⟩
    · rw [hhalf]
      simp only [hat]
      exact tU
    · rw [hdeg]
      unfold geomDeg
      simp only [hat]
      exact t1
end GlobalTheory.CompanionTheory.Ar.Giv
