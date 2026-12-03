-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__holoMap_proj_8041ddb5841f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:34:52.584159+00:00
-- url     : https://prove2.me/submissions/aff1c17d-e0ff-4334-b391-3d99a7f7f12a

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_c0.hex_81.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProjectionOfChartAnalyticStatement
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_eb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgePotentialSmoothOffBoundaryStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_c0.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominatingStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_cd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmoothStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f1.hex_c8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HoloMapProj
import Theorems.hex_93.hex_ad.Thm_P2M_LevelTowerAlt_Comparison__proj_eq_c9bf6ece50c8
import Theorems.hex_24.hex_ff.Thm_P2M_LevelTowerAlt_Comparison__exists_read_8460c19f799b
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_89.hex_f3.Thm_GlobalTheory_CompanionTheory_Relay_projection_of_chart_analytic
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_11.hex_1d.Thm_GlobalTheory_T_projection_of_chart_analytic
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
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c5.hex_2b.Thm_P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
import Theorems.hex_f7.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__LocRe_congr_292239221ab9
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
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
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (M : XModel D) {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (U : X → Set X)
    (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x) (lv : X → X → (Σ k, J k) → ℂ) (hl : ∀ x p, A.HoloOn (U x) fun y => lv x y p)
    (hm : ∀ x, ∀ y ∈ U x, lv x y ∈ mcPts (mCoordIdeal D.y))
    (ho : ∀ x, ∀ y ∈ U x, M.proj (lv y y) = M.proj (lv x y)) : HoloMap A M.atlas fun x => M.proj (lv x x) := by
  have hc : ∀ x, ContinuousAt (lv x) x := fun x => continuousAt_pi.2 fun p => holo_cont (hl x p) (hU x).2
  have hn : ∀ x, U x ∈ 𝓝 x := fun x => (hU x).1.mem_nhds (hU x).2
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun j k y hy => ?_⟩
  · have h1 := (M.cont _ (hm x x (hU x).2)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hc x).tendsto, Filter.mem_of_superset (hn x) (hm x)⟩)
    exact h1.congr' (Filter.mem_of_superset (hn x) fun y hy => (ho x y hy).symm)
  · obtain ⟨x, hx⟩ : ∃ x, x = (A.chart j).symm y := ⟨_, rfl⟩
    obtain ⟨a, T, hT, hb, h⟩ := exists_read D (hm x x (hU x).2)
    have h0 := h.self_of_nhds (hm x x (hU x).2)
    have hp : ∀ z ∈ mcPts (mCoordIdeal D.y), T z ∈ Metric.ball 0 1 ∧ SameOrbit z ((D.chart a).γ (T z)) →
        M.proj ((D.chart a).γ (T z)) = M.proj z := fun z hz h' => (proj_eq M hz ((D.chart a).mem _ h'.1)).2 h'.2
    have h1 := (GlobalTheory.T.projection_of_chart_analytic K J II Ψ Ω W D M a k _ hb (by
      rw [hp _ (hm x x (hU x).2) h0, hx]; exact hy.2)).1
    have h2 : AnalyticAt ℂ (fun y' => lv x ((A.chart j).symm y')) y :=
      analyticAt_pi_iff.2 fun p => hl x p j y ⟨hy.1, by rw [Set.mem_preimage, ← hx]; exact (hU x).2⟩
    have h3 : AnalyticAt ℂ (T ∘ fun y' => lv x ((A.chart j).symm y')) y := AnalyticAt.comp (by rwa [← hx]) h2
    have h4 := AnalyticAt.comp (f := T ∘ fun y' => lv x ((A.chart j).symm y')) (x := y)
      (by rw [Function.comp_apply, ← hx]; exact h1) h3
    refine h4.congr ?_
    have hs : Tendsto (A.chart j).symm (𝓝 y) (𝓝 x) := hx ▸ (A.chart j).continuousAt_symm hy.1
    filter_upwards [hs.eventually (hn x), hs.eventually ((hc x).eventually h)] with y' h5 h6
    simp only [Function.comp_apply]
    rw [hp _ (hm x _ h5) (h6 (hm x _ h5)), ho x _ h5]
end LevelTowerAlt.Comparison₂
