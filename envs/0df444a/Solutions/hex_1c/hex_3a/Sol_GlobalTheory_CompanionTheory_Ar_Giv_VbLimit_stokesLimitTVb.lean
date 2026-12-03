-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.stokesLimitTVb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:33:36.08315+00:00
-- url     : https://prove2.me/submissions/10059a8a-3da2-44f2-a346-8242975dadb2

import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_congr
import Theorems.hex_84.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_isPsh_shift
import Theorems.hex_26.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_potential_nbarQ
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_T_cuspWeight_factors_through_measurable_log_bounded
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_T_local_holomorphic_section_of_potential
import Theorems.hex_45.hex_b5.Thm_GlobalTheory_T_local_section_of_potential_on_model
import Theorems.hex_cb.hex_45.Thm_GlobalTheory_T_mixed_integral_model_formula
import Theorems.hex_37.hex_b0.Thm_GlobalTheory_T_mixed_integral_tendsto_off_divisor
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_41.hex_5a.Thm_GlobalTheory_T_regularized_weight_psh_and_bounds
import Theorems.hex_6a.hex_6c.Thm_GlobalTheory_T_regularized_weight_tendsto_C2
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
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
theorem _root_.solution : StokesLimitTVb.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X B p q hp hpq
  classical
  have hq : 1 ≤ q := hp.trans hpq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hΨ : ∃ Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ), IsGoodProj (mCoordIdeal D.y) Q
  swap
  · refine ⟨0, ?_⟩
    have h0 : X.Vb B p q = fun _ => 0 := by
      funext t
      unfold ComponentSetting.Vb ptsIntegral
      rw [dif_neg hΨ]
    rw [h0]
    exact tendsto_const_nhds
  obtain ⟨Θ, hΘ, hΘs⟩ := GlobalTheory.T.local_holomorphic_section_of_potential K ι (mCoordIdeal D.y) D.n X.M D.A' D.A'_pos.1
  have hΘp : IsPosPot X.M.atlas Θ := GlobalTheory.T.local_section_of_potential_on_model II Ψ K ι Ω E D X.M Θ hΘ hΘs
  obtain ⟨-, ⟨C₁, hC₁⟩, hε⟩ := GlobalTheory.T.regularized_weight_psh_and_bounds K ι (mCoordIdeal D.y) D.n X.M D.Xo (muLine X.H) X.S Θ X.S_tied hΘ hΘp
  obtain ⟨hYo, hnull, -, -⟩ := GlobalTheory.T.regular_chart_data_properties D.n X.M.Xc X.M.atlas X.S.R
  obtain ⟨G, Cg, hGm, hGb, hGe⟩ := GlobalTheory.T.cuspWeight_factors_through_measurable_log_bounded II Ψ K ι Ω E D O Lt X
  set R := X.S.R with hR
  set c : ℝ := (p : ℝ) / q with hc
  have hc0 : 0 ≤ c := by positivity
  set Pp : LocPot X.M.Xc := R.th + Θ.rsmul c with hPp
  have hPpot : IsPotential X.M.atlas Pp := isPotentialAdd _ _ _ R.th_pot (isPotentialRsmul _ c Θ hΘ)
  set G₀ : X.M.Xc → ℝ := fun x => R.Yo.indicator G x / 2 with hG₀
  have hG₀Yo : ∀ x ∈ R.Yo, G₀ x = G x / 2 := fun x hx => by
    simp only [hG₀, Set.indicator_of_mem hx]
  have hlog : ∀ x ∈ R.Yo, 0 ≤ Real.log (R.r x) := fun x hx => Real.log_nonneg (R.one_le_r x hx)
  set C : ℝ := |C₁| + |R.Clog| + |Cg| with hCdef
  have hC1 : |C₁| ≤ C := by
    have := abs_nonneg R.Clog
    have := abs_nonneg Cg
    simp only [hCdef]
    linarith
  have hC2 : |R.Clog| ≤ C := by
    have := abs_nonneg C₁
    have := abs_nonneg Cg
    simp only [hCdef]
    linarith
  have hC3 : |Cg| ≤ C := by
    have := abs_nonneg C₁
    have := abs_nonneg R.Clog
    simp only [hCdef]
    linarith
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC1
  have hconv := GlobalTheory.T.mixed_integral_tendsto_off_divisor D.n X.M.Xc X.M.atlas R Θ hΘ hΘp (fun _ => Pp) (fun _ => R.ph)
    (fun _ t => X.S.regWeight t) G₀ (fun _ => G₀) C (fun _ => hPpot) (fun _ => R.ph_smooth) ?_ ?_ ?_ ?_
  · obtain ⟨-, hMI, hT⟩ := hconv
    refine ⟨_, hT.congr' ?_⟩
    filter_upwards [hMI, hC₁] with t hMIt hC₁t
    obtain ⟨hsm, -⟩ := hC₁t
    have hpush := GlobalTheory.T.mixed_integral_model_formula K ι (mCoordIdeal D.y) D.n X.M hΨ.choose R.Yo ∅ ∅ (fun _ => (q : ℝ)⁻¹)
      (fun _ => X.NbarQ B p q t) (fun _ => Pp + LocPot.ofFun (X.S.regWeight t))
      (fun z => X.Cd.cuspWeight z / 2) G₀ D.arith hΨ.choose_spec hYo
      (fun j => by simpa using (hnull j))
      (fun Ψ' _ => by simp)
      (fun _ x => fun j => ((isPotentialAdd _ _ _ hPpot (isPotential_ofFun _ _ hsm)).1 x j).mono
        fun u hu => ⟨hu.1, hu.2.1⟩)
      (fun _ x y₀ hy => potential_nbarQ X Θ hΘs hYo B p q hq t x y₀ hy)
      (fun z hz _ hzY _ => by
        show X.Cd.cuspWeight z / 2 = G₀ (X.M.proj z)
        rw [hG₀Yo _ hzY, hGe z hz hzY])
      ?_
    · have hVb : X.Vb B p q t = ptsIntegralAt (mCoordIdeal D.y) hΨ.choose
          (fun _ z => (q : ℝ)⁻¹ * Real.log ((X.NbarQ B p q t).h z)) (fun z => X.Cd.cuspWeight z / 2) := by
        unfold ComponentSetting.Vb ptsIntegral
        rw [dif_pos hΨ]
        congr 1
        funext _ z
        simp only [ComponentSetting.omN]
        rw [div_eq_inv_mul]
      rw [hVb]
      exact ((hpush.2.2 hMIt).2).symm
    · intro j
      letI : MeasurableSpace X.M.Xc := borel X.M.Xc
      haveI : BorelSpace X.M.Xc := ⟨rfl⟩
      have h1 : AEMeasurable (X.M.atlas.chart j).symm (volume.restrict (X.M.atlas.chart j).target) :=
        (X.M.atlas.chart j).continuousOn_symm.aemeasurable (X.M.atlas.chart j).open_target.measurableSet
      have h2 : Measurable G₀ := (by fun_prop : Measurable fun v : ℝ => v / 2).comp hGm
      exact (h2.comp_aemeasurable h1).aestronglyMeasurable
  · filter_upwards [hC₁, hε 1 one_pos] with t ht hpsh i
    obtain ⟨hsm, hb⟩ := ht
    refine ⟨hsm, isPsh_shift hc0 R.th_pot hΘ hΘp hsm hpsh, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hb x hx
    have h3 := R.ph_ge x hx
    have hl := hlog x hx
    have hle : X.S.regWeight t x ≤ C := h2.trans ((le_abs_self _).trans hC1)
    refine ⟨abs_le.2 ⟨?_, ?_⟩, hle⟩
    · have : -(R.Clog * Real.log (R.r x)) ≥ -(C * Real.log (R.r x)) := by
        have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC2) hl
        linarith
      nlinarith
    · have := mul_nonneg hC0 hl
      linarith
  · intro i j K' hK' hc'
    exact GlobalTheory.T.regularized_weight_tendsto_C2 K ι (mCoordIdeal D.y) D.n X.M D.Xo (muLine X.H) X.S X.S_tied j K' hK' hc'
  · refine Eventually.of_forall fun t => ⟨?_, fun x hx => ?_⟩
    · have hind : R.Yo.indicator G₀ = G₀ := by
        funext x
        by_cases hx : x ∈ R.Yo
        · simp [hx]
        · simp [hx, hG₀]
      show @Measurable X.M.Xc ℝ (borel X.M.Xc) _ (R.Yo.indicator G₀)
      rw [hind]
      exact (by fun_prop : Measurable fun v : ℝ => v / 2).comp hGm
    · show |G₀ x| ≤ C + C * Real.log (R.r x)
      rw [hG₀Yo x hx, abs_div, abs_two]
      have h1 := hGb x hx
      have hl := hlog x hx
      have h2 : Cg * Real.log (R.r x) ≤ C * Real.log (R.r x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC3) hl
      have h3 : Cg ≤ C := (le_abs_self _).trans hC3
      have h4 := abs_nonneg (G x)
      have h5 := mul_nonneg hC0 hl
      linarith
  · intro K' _ _
    exact fun u hu => Eventually.of_forall fun t x _ => by simpa using mem_uniformity_of_eq hu rfl
end GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
