-- Prove2me | solution 1 for LevelTowerAlt.levi_positive_reference_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:12:43.331657+00:00
-- url     : https://prove2.me/submissions/4bd39774-b20c-43c0-9e0e-e17ae4fdca3d

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
import Definitions.hex_2b.hex_91.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviPositiveReferenceLine
import Theorems.hex_82.hex_4d.Thm_LevelTowerAlt_levi_margin
import Theorems.hex_b3.hex_20.Thm_LevelTowerAlt_coneTangent_fderiv
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_e2.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesStep_isOpen_multicone_ce8187823631
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W), ∃ δ > (0 : ℝ), ∀ a, ∀ t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ, ‖t‖ ≤ 1 / 2 → ∀ v, δ * ‖v‖ ^ 2 ≤ levi (fun t' => Real.log (D.A'.h ((D.chart a).γ t'))) t v := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D
  have key : ∀ a, ∃ δ > (0 : ℝ), ∀ t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ, ‖t‖ ≤ 1 / 2 → ∀ v,
      δ * ‖v‖ ^ 2 ≤ levi (fun t' => Real.log (D.A'.h ((D.chart a).γ t'))) t v := by
    intro a
    have hφ : ∀ t ∈ Metric.ball (0 : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) 1,
        ContDiffAt ℝ 2 (fun z => Real.log (D.A'.h z)) ((D.chart a).γ t) := fun t ht => by
      have hz := (D.chart a).mem t ht
      exact ((D.A'_pos.1.contDiffAt (StokesStep.isOpen_multicone.mem_nhds hz.1)).of_le
        (WithTop.coe_le_coe.mpr le_top)).log (D.A'.pos _ hz.1).ne'
    refine LevelTowerAlt.levi_margin (fun t ht => ?_) fun t ht v hv => ?_
    · exact ((hφ t ht).comp t
        (((D.chart a).analytic t ht).restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
    · have hτ := (D.chart a).analytic t ht
      have h1 := ReciprocityTheory.AnForm.levi_comp v hτ (hφ t ht)
      change 0 < levi ((fun z => Real.log (D.A'.h z)) ∘ (D.chart a).γ) t v
      rw [h1]
      refine D.A'_pos.2 _ ((D.chart a).mem t ht) _ (LevelTowerAlt.coneTangent_fderiv hτ.differentiableAt ?_ v)
        fun c hc => hv ((D.chart a).immersion t ht v ⟨c, hc⟩)
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with y hy using (D.chart a).mem y hy
  choose δ hδ h using key
  obtain ⟨m, hm, hle⟩ : ∃ m > (0 : ℝ), ∀ a, m ≤ δ a := by
    rcases isEmpty_or_nonempty (Fin D.nCharts) with h0 | h0
    · exact ⟨1, one_pos, fun a => h0.elim a⟩
    · obtain ⟨a₀, h₀⟩ := Finite.exists_min δ
      exact ⟨δ a₀, hδ a₀, h₀⟩
  exact ⟨m, hm, fun a t ht v => (mul_le_mul_of_nonneg_right (hle a) (by positivity)).trans (h a t ht v)⟩
end LevelTowerAlt
