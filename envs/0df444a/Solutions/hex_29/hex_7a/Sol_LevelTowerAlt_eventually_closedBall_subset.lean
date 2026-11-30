-- Prove2me | solution 1 for LevelTowerAlt.eventually_closedBall_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:50:44.33653+00:00
-- url     : https://prove2.me/submissions/1c82e786-40eb-46dc-a2f4-75e4b41ac97c

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e8.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedRegularizationAsymptotic
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts contDiffAt_comp_symm_of_smoothOn)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)
namespace LevelTowerAlt
theorem _root_.solution (P : PotentialCharts M.atlas) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ closure (P.mid j),
      Metric.closedBall (P.chart j x) t ⊆ (P.chart j).target := by
  have hK : ∀ j, ∃ ε > (0 : ℝ), Metric.cthickening ε (P.chart j '' closure (P.mid j)) ⊆ (P.chart j).target := by
    intro j
    have hc : IsCompact (P.chart j '' closure (P.mid j)) :=
      (isClosed_closure.isCompact).image_of_continuousOn ((P.chart j).continuousOn.mono (P.closure_mid j))
    have hsub : P.chart j '' closure (P.mid j) ⊆ (P.chart j).target := by
      rintro _ ⟨x, hx, rfl⟩
      exact (P.chart j).map_source (P.closure_mid j hx)
    exact hc.exists_cthickening_subset_open (P.chart j).open_target hsub
  choose ε hε hsub using hK
  rw [Filter.eventually_all]
  intro j
  filter_upwards [Ioo_mem_nhdsGT (hε j)] with t ht x hx
  exact (Metric.closedBall_subset_cthickening (Set.mem_image_of_mem _ hx) t).trans
    ((Metric.cthickening_mono ht.2.le _).trans (hsub j))
end LevelTowerAlt
