-- Prove2me | solution 1 for GlobalTheory.PeakWeight.levi_lower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:56:30.302522+00:00
-- url     : https://prove2.me/submissions/95bf9d59-103e-4674-aef7-303ad2bd7717

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallWeightPotentialDensityBoundsStatement
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentityStatement
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormsTransportToOrthonormalChartOriginStatement
import Definitions.hex_d7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMarginOrthonormalChartOriginStatement
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormCutoffLogWeightLowerBoundStatement
import Definitions.hex_31.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDerivCutoffNormSqBoundAnnulusStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallExtendByZeroInvariantStatement
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNotMemChartBallSaturationStatement
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantExtensionMeasurableContDiffOnChartStatement
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeights
import Theorems.hex_c1.hex_02.Thm_GlobalTheory_InterpCompare_levi_transport
import Theorems.hex_98.hex_63.Thm_GlobalTheory_PeakWeight_leviM_phla_lact
import Theorems.hex_dc.hex_f8.Thm_GlobalTheory_PeakWeight_levi_ball
import Theorems.hex_14.hex_da.Thm_GlobalTheory_T_chartBall_weightPotential_density_bounds
import Theorems.hex_8e.hex_72.Thm_GlobalTheory_T_eventually_not_mem_chartBall_saturation
import Theorems.hex_8c.hex_96.Thm_GlobalTheory_T_leviForms_transport_to_orthonormal_chart_origin
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_T_leviMargin_orthonormal_chart_origin
import Theorems.hex_09.hex_10.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_rmul__da3d10a12e1f
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_a0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_diff
import Theorems.hex_b3.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_OmF_lact
import Theorems.hex_55.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_lact
import Theorems.hex_20.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_isOrth_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_3f.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_leviV_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PeakWeight
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (X : Data E r) {x : Frame X.Ψ r} (hx : IsOrth X x) (hp0 : 0 < X.p0) (hp1 : X.p0 < r)
    (la : Wt X.Ψ r) {g bb K M ρ : ℝ} (hg : 0 ≤ g) (hbb : 0 ≤ bb) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hm : 2 * (K + M) ≤ g - bb - 2 * r) (hρ : ρ < 1 / (100 * (r : ℝ) ^ 2))
    (h1 : ∀ τ (a b : Fin r), (b : ℕ) = a + 1 → (b : ℕ) ≠ X.p0 → g ≤ (la τ a : ℝ) - la τ b)
    (h2 : ∀ τ (a b : Fin r), (a : ℕ) = 0 → (b : ℕ) = r - 1 → g ≤ (la τ b : ℝ) - la τ a)
    {η : V (nd X) → ℝ} {ψ : Frame X.Ψ r → ℝ}
    (hη : ∀ z (ξ : Fin (nd X) → ℂ), -(K * ∑ j, ‖ξ j‖ ^ 2) ≤ (leviV (nd X) (fun w => ((η w : ℝ) : ℂ)) z ξ).re)
    (ha : ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, ∀ z : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) →
      ψ (lact γ (rmul (cpt X x z) b)) = η z)
    (hb : ∀ y, (¬ ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z : V (nd X), ‖z‖ ≤ ρ ∧
      y = lact γ (rmul (cpt X x z) b)) → ψ y = 0)
    (hl : ∀ γ ∈ X.Γ, ∀ y, ψ (lact γ y) = ψ y) (hr' : ∀ y, ∀ b ∈ Bor X.Ψ r, ψ (rmul y b) = ψ y)
    (hs : ContDiffOn ℝ ∞ (fun w => ψ (cpt X x w)) (OmF X x)) :
    (∀ z : V (nd X), ‖z‖ < 1 / (100 * (r : ℝ) ^ 2) → ∀ ξ : Fin (nd X) → ℂ,
      M * ∑ j, ‖ξ j‖ ^ 2 ≤ smoothLevi X la bb x z ξ + leviM X ψ x z ξ) ∧
    ∀ z ∈ OmF X x, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ smoothLevi X la bb x z ξ + leviM X ψ x z ξ := by
  have hr : 0 < r := hp0.trans hp1
  have hdom : ∀ z : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → z ∈ OmF X x := fun z hz =>
    (GlobalTheory.T.chartBall_weightPotential_density_bounds E r X 0 x z hx hz).1
  have hball : ∀ z : V (nd X), ‖z‖ < 1 / (100 * (r : ℝ) ^ 2) → ∀ ξ : Fin (nd X) → ℂ,
      M * ∑ j, ‖ξ j‖ ^ 2 ≤ smoothLevi X la bb x z ξ + leviM X ψ x z ξ := by
    intro z hz ξ
    obtain ⟨x1, ξ', ho, e, hle⟩ := levi_ball X hx hr hz.le ξ
    have hO := GlobalTheory.T.leviMargin_orthonormal_chart_origin E r X la x1 g bb hp0 hp1 ho hg hbb h1 h2 ξ'
    have hev : (fun w => ((ψ (cpt X x w) : ℝ) : ℂ)) =ᶠ[𝓝 z] fun w => ((η w : ℝ) : ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      have := ha 1 X.Γ.one_mem _ (ExtFPf.oneF_mem X) w (le_of_lt hw)
      rw [ExtFPf.rmul_oneF, KU.lact_one] at this
      rw [this]
    have hψ : leviM X ψ x z ξ = (leviV (nd X) (fun w => ((η w : ℝ) : ℂ)) z ξ).re := by
      rw [leviM, leviV_congr hev]
    have h3 := hη z ξ
    have hS : 0 ≤ ∑ j, ‖ξ j‖ ^ 2 := by positivity
    have hS' : 0 ≤ ∑ j, ‖ξ' j‖ ^ 2 := by positivity
    rw [smoothLevi, e, e, e, hψ]
    nlinarith [mul_le_mul_of_nonneg_right hm hS', mul_le_mul_of_nonneg_left hle (add_nonneg hK hM)]
  refine ⟨hball, fun z hz ξ => ?_⟩
  by_cases hc : ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z' : V (nd X), ‖z'‖ ≤ ρ ∧
      cpt X x z = lact γ (rmul (cpt X x z') b)
  · obtain ⟨γ, hγ, b, hbB, z1, hz1, e⟩ := hc
    have hz1' := hz1.trans_lt hρ
    have hz1O := hdom z1 hz1'.le
    have e' : cpt X x z = rmul (cpt X (lact γ x) z1) b := by
      rw [e, KU.cpt_lact, KU.lact_rmul']
    obtain ⟨ξ', e1, e2⟩ := GlobalTheory.InterpCompare.levi_transport X (KU.isOrth_lact X hγ hx) hz
      (by rw [KU.OmF_lact X hγ]; exact hz1O) hbB e' ξ
    have hfun : (fun w => ψ (cpt X (lact γ x) w)) = fun w => ψ (cpt X x w) := by
      funext w; rw [KU.cpt_lact, hl γ hγ]
    have e3 := e2 ψ (fun γ' hγ' y _ b' hb' => by rw [hl γ' hγ', hr' y b' hb'])
      (by
        rw [hfun]
        exact (hs.contDiffAt ((ExF.isOpen_OmF X x).mem_nhds hz1O)).of_le HE.two_le_inf)
    have e4 : leviM X ψ (lact γ x) z1 ξ' = leviM X ψ x z1 ξ' := by
      simp only [leviM, KU.cpt_lact, hl γ hγ]
    have := hball z1 hz1' ξ'
    rw [smoothLevi] at this ⊢
    rw [e1, e1, e1, e3, e4, leviM_phla_lact X hγ, leviM_phla_lact X hγ, leviM_phla_lact X hγ]
    exact le_trans (by positivity) this
  · have hev := GlobalTheory.T.eventually_not_mem_chartBall_saturation E r X x ρ (fun w hw => hdom w (hw.trans hρ.le)) _ hz hc
    have hev' : (fun w => ((ψ (cpt X x w) : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ => (((0 : ℝ) : ℝ) : ℂ) := by
      filter_upwards [(IW.cpt_diff X x).continuous.continuousAt.eventually hev] with w hw
      rw [hb _ hw]
    have hψ : leviM X ψ x z ξ = 0 := by
      rw [leviM, leviV_congr hev']
      have : ∀ k, wdb (nd X) k (fun _ : V (nd X) => (((0 : ℝ) : ℝ) : ℂ)) = fun _ => 0 := by
        intro k; funext y; simp [wdb]
      simp only [leviV, this]
      simp [wd]
    obtain ⟨x1, ho, b, hbB, hxb⟩ := ortho_holds r X _ hz
    obtain ⟨ξ', e, -⟩ := GlobalTheory.T.leviForms_transport_to_orthonormal_chart_origin E r X x x1 b z ho hz hbB hxb ξ
    have hO := GlobalTheory.T.leviMargin_orthonormal_chart_origin E r X la x1 g bb hp0 hp1 ho hg hbb h1 h2 ξ'
    rw [smoothLevi, e, e, e, hψ, add_zero]
    exact le_trans (mul_nonneg (by linarith) (by positivity)) hO
