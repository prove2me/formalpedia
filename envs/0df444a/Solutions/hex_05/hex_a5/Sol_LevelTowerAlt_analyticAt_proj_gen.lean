-- Prove2me | solution 1 for LevelTowerAlt.analyticAt_proj_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:28.088299+00:00
-- url     : https://prove2.me/submissions/d413575c-8f88-4eeb-806b-58c19564e894

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Theorems.hex_19.hex_b9.Thm_LevelTowerAlt_analyticAt_torusSmul
import Theorems.hex_5a.hex_27.Thm_LevelTowerAlt_proj_torusSmul
import Theorems.hex_96.hex_84.Thm_LevelTowerAlt_chart_local_gen
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
import Theorems.hex_e7.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open Filter Topology Metric
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular (analyticAt_comp_symm_of_holoOn contDiffAt_comp_symm_of_smoothOn)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)
namespace LevelTowerAlt
theorem _root_.solution {P : Ideal (MRing J)} {n : ℕ} (hP : IsMultiHomogIdeal P) (M : CxModel P n)
    {Bd : Set ((Σ k, J k) → ℂ)} (χ : SncChart P n Bd) {e : OpenPartialHomeomorph M.Xc (Fin n → ℂ)}
    (he : IsCompatChart M.atlas e) {t : Fin n → ℂ} (ht : t ∈ ball (0 : Fin n → ℂ) 1)
    (hT : ∃ (V : Set ((Σ k, J k) → ℂ)) (T : ((Σ k, J k) → ℂ) → Fin n → ℂ), IsOpen V ∧ χ.γ t ∈ V ∧
      AnalyticOnNhd ℂ T V ∧ T (χ.γ t) = t ∧ ∀ z ∈ V ∩ mcPts P, T z ∈ Metric.ball 0 1 ∧
        ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c (χ.γ (T z)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → (Σ k, J k) → ℂ} {u : E} (hg : AnalyticAt ℂ g u)
    (hm : ∀ᶠ v in 𝓝 u, g v ∈ mcPts P) (hsrc : M.proj (g u) ∈ e.source)
    {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (hgu : g u = torusSmul c (χ.γ t)) :
    AnalyticAt ℂ (fun v => e (M.proj (g v))) u := by
  have hF := (chart_local_gen hP M χ he ht
    (by rw [← proj_torusSmul hP M (χ.mem t ht) hc, ← hgu]; exact hsrc) hT).1
  obtain ⟨V, T, hV, htV, hTa, hTt, hTV⟩ := hT
  have hc' : ∀ k, c⁻¹ k ≠ 0 := fun k => inv_ne_zero (hc k)
  let g' : E → (Σ k, J k) → ℂ := fun v => torusSmul c⁻¹ (g v)
  have hg' : AnalyticAt ℂ g' u := analyticAt_torusSmul (fun _ => analyticAt_const) hg
  have hg0 : g' u = χ.γ t := by
    funext p
    show c⁻¹ p.1 * g u p = _
    rw [hgu]
    simp [torusSmul, inv_mul_cancel_left₀ (hc p.1)]
  have h1 : AnalyticAt ℂ (fun v => T (g' v)) u :=
    AnalyticAt.comp (g := T) (f := g') (by rw [hg0]; exact hTa _ htV) hg'
  have h2 : AnalyticAt ℂ (fun v => e (M.proj (χ.γ (T (g' v))))) u :=
    AnalyticAt.comp (g := fun t' => e (M.proj (χ.γ t'))) (f := fun v => T (g' v)) (by rw [hg0, hTt]; exact hF) h1
  refine h2.congr ?_
  filter_upwards [hm, hg'.continuousAt.eventually (hV.mem_nhds (by rw [hg0]; exact htV))] with v hv hvV
  have hm' : g' v ∈ mcPts P := VertFactorSmooth.torusSmul_mem_mcPts hP hv hc'
  obtain ⟨hb, d, hd, hz⟩ := hTV _ ⟨hvV, hm'⟩
  rw [(M.fibre _ (χ.mem _ hb) _ hm').2 ⟨d, hd, hz⟩, proj_torusSmul hP M hv hc']
end LevelTowerAlt
