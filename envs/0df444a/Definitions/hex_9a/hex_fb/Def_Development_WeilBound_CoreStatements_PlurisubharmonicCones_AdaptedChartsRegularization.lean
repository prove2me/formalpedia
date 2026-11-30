-- Prove2me | Definitions.hex_9a.hex_fb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AdaptedChartsRegularization
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_AdaptedChartsRegularization
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:31.554642+00:00
-- url     : https://prove2.me/theorems/9afbac83-0db8-5732-a646-93b9e1b6cc42
-- title:
--   Adapted Charts Regularization
-- statement:
--   Definitions and structural lemmas for Adapted Charts Regularization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AdaptedChartsRegularization.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_eb.hex_48.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdEqZeroIffCoordDiv
import Definitions.hex_44.hex_79.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SymmetricChartsCutoffFamily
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
section
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M.PLAux (chartPush)
open scoped ContDiff
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
def IsPiece (S : Finset (Fin D.n)) (g : (Fin D.n → ℂ) → (Σ k, J k) → ℂ) : Prop :=
  AnalyticOnNhd ℂ g (Metric.ball 0 2) ∧ (∀ y ∈ Metric.ball (0 : Fin D.n → ℂ) 2, g y ∈ mcPts (mCoordIdeal D.y)) ∧
    (∀ y ∈ Metric.ball (0 : Fin D.n → ℂ) 2, ∀ y' ∈ Metric.ball (0 : Fin D.n → ℂ) 2, ∀ c : K → ℂ, (∀ k, c k ≠ 0) →
      g y = torusSmul c (g y') → y = y') ∧
    ∀ y ∈ Metric.ball (0 : Fin D.n → ℂ) 2, g y ∈ D.Bd ↔ y ∈ coordDiv S
variable (M : XModel D) (P : PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n))
end
end LevelTowerAlt


