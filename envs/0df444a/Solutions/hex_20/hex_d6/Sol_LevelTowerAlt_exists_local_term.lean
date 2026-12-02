-- Prove2me | solution 1 for LevelTowerAlt.exists_local_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:25:50.200864+00:00
-- url     : https://prove2.me/submissions/2d58c350-4056-4d67-a3e7-498d128f60f8

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_eb.hex_48.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdEqZeroIffCoordDiv
import Definitions.hex_44.hex_79.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SymmetricChartsCutoffFamily
import Definitions.hex_9a.hex_fb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AdaptedChartsRegularization
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_8e.hex_4e.Thm_LevelTowerAlt_analyticAt_proj
import Theorems.hex_ed.hex_d4.Thm_LevelTowerAlt_exists_smooth_log_diff
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M.PLAux (chartPush)
open scoped ContDiff
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
variable (M : XModel D) (P : PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n))
namespace LevelTowerAlt
theorem _root_.solution (hA : Adapted M P S) {T : Finset (Fin D.n)} {g : (Fin D.n → ℂ) → (Σ k, J k) → ℂ}
    (hg : IsPiece D T g) (k : Fin P.N) {b : (Fin D.n → ℂ) → ℝ} (hbc : IsCompact (tsupport b))
    (hbt : tsupport b ⊆ (P.chart k).target) {y₀ : Fin D.n → ℂ} (hy₀ : y₀ ∈ Metric.ball (0 : Fin D.n → ℂ) 2) :
    ∃ q : (Fin D.n → ℂ) → ℝ, ContDiffAt ℝ ∞ q y₀ ∧ ∀ᶠ y in 𝓝 y₀, y ∉ coordDiv T →
      chartPush (P.chart k) b (M.proj (g y)) * ∑ i ∈ S k, Real.log (‖P.chart k (M.proj (g y)) i‖ ^ 2)⁻¹ =
        chartPush (P.chart k) b (M.proj (g y)) * (∑ i ∈ T, Real.log (‖y i‖ ^ 2)⁻¹ + q y) := by
  set e := P.chart k with he
  have hmemev : ∀ᶠ v in 𝓝 y₀, g v ∈ mcPts (mCoordIdeal D.y) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy₀) hg.2.1
  have hpc : ContinuousAt (fun y => M.proj (g y)) y₀ :=
    ((M.cont _ (hg.2.1 y₀ hy₀)).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨(hg.1 y₀ hy₀).continuousAt, hmemev⟩)
  have hKc : IsCompact (e.symm '' tsupport b) :=
    hbc.image_of_continuousOn (e.continuousOn_symm.mono hbt)
  have hF : ∀ x, chartPush e b x ≠ 0 → x ∈ e.symm '' tsupport b := by
    intro x hx
    unfold chartPush at hx
    by_cases hxs : x ∈ e.source
    · rw [Set.indicator_of_mem hxs] at hx
      exact ⟨e x, subset_tsupport _ hx, e.left_inv hxs⟩
    · rw [Set.indicator_of_notMem hxs] at hx
      exact absurd rfl hx
  by_cases h : M.proj (g y₀) ∈ e.symm '' tsupport b
  · obtain ⟨t, ht, hte⟩ := h
    have hs : M.proj (g y₀) ∈ e.source := by
      rw [← hte]
      exact e.map_target (hbt ht)
    have hΦ : AnalyticAt ℂ (fun y => e (M.proj (g y))) y₀ :=
      analyticAt_proj D M (P.compat k) (hg.1 y₀ hy₀) hmemev hs
    have hU : Metric.ball (0 : Fin D.n → ℂ) 2 ∩ (fun y => M.proj (g y)) ⁻¹' e.source ∈ 𝓝 y₀ :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy₀) (hpc.preimage_mem_nhds (e.open_source.mem_nhds hs))
    have hinj : Set.InjOn (fun y => e (M.proj (g y)))
        (Metric.ball (0 : Fin D.n → ℂ) 2 ∩ (fun y => M.proj (g y)) ⁻¹' e.source) := by
      intro y hy y' hy' hyy
      have h1 : M.proj (g y) = M.proj (g y') := e.injOn hy.2 hy'.2 hyy
      obtain ⟨c, hc, hcz⟩ := (M.fibre _ (hg.2.1 y hy.1) _ (hg.2.1 y' hy'.1)).1 h1
      exact (hg.2.2.1 y' hy'.1 y hy.1 c hc hcz).symm
    have hdiv : ∀ᶠ y in 𝓝 y₀, (y ∈ coordDiv T ↔ e (M.proj (g y)) ∈ coordDiv (S k)) := by
      filter_upwards [hU] with y hy
      exact (hg.2.2.2 y hy.1).symm.trans (hA k (g y) (hg.2.1 y hy.1) hy.2)
    obtain ⟨q, hq, hqev⟩ := exists_smooth_log_diff hΦ hU hinj hdiv
    refine ⟨q, hq, ?_⟩
    filter_upwards [hqev] with y hy hyT
    exact congrArg (fun s => chartPush e b (M.proj (g y)) * s) (hy hyT)
  · have hev : ∀ᶠ y in 𝓝 y₀, M.proj (g y) ∉ e.symm '' tsupport b :=
      hpc.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds h)
    refine ⟨0, contDiffAt_const, ?_⟩
    filter_upwards [hev] with y hy _
    have h0 : chartPush e b (M.proj (g y)) = 0 := by
      by_contra hne
      exact hy (hF _ hne)
    rw [h0, zero_mul, zero_mul]
end LevelTowerAlt
