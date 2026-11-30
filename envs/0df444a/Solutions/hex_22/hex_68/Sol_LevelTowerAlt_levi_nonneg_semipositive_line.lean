-- Prove2me | solution 1 for LevelTowerAlt.levi_nonneg_semipositive_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:39.135738+00:00
-- url     : https://prove2.me/submissions/98999a8d-804e-45a0-aa30-2f0e3e592a9a

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChartStatement
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e0.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviNonnegSemipositiveLine
import Theorems.hex_18.hex_74.Thm_LevelTowerAlt_coneTangent_inv
import Theorems.hex_d7.hex_72.Thm_LevelTowerAlt_levi_of_chart
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c0.hex_6d.Thm_GlobalTheory_T_cone_tangent_lift_in_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (A : HermLine J), IsSmoothHerm A → (∀ a, ∀ t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ, ‖t‖ ≤ 1 / 2 → ∀ v, 0 ≤ levi (fun t' => Real.log (A.h ((D.chart a).γ t'))) t v) → IsSemipositiveH (mCoordIdeal D.y) A := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D A hA h
  refine ⟨hA, fun z hz w hw => ?_⟩
  obtain ⟨a, t, ht, c, hc, rfl⟩ := D.chart_cover z hz
  have ht' : t ∈ Metric.ball (0 : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) 1 :=
    mem_ball_zero_iff.2 (ht.trans_lt (by norm_num))
  obtain ⟨u, c', hu⟩ := GlobalTheory.T.cone_tangent_lift_in_chart K J II Ψ Ω W D a t ht' _
    (coneTangent_inv D.arith.2.1.2.1 ((D.chart a).mem t ht') hc hw)
  exact (h a t ht u).trans_eq (levi_of_chart (D.chart a) hA ht' hc hu).symm
end LevelTowerAlt
