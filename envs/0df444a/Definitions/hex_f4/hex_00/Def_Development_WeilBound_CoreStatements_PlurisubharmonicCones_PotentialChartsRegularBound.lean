-- Prove2me | Definitions.hex_f4.hex_00.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PotentialChartsRegularBound
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_PotentialChartsRegularBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:28:00.752008+00:00
-- url     : https://prove2.me/theorems/f400cf7c-a40c-5b51-97c3-d1f8a6cb56c8
-- title:
--   Potential Charts Regular Bound
-- statement:
--   Definitions and structural lemmas for Potential Charts Regular Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/PotentialChartsRegularBound.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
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
namespace LevelTowerAlt.Bdd
open Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} (M : XModel D)
def Yo : Set M.Xc := {x | (M.surj x).choose ∉ D.Bd}
noncomputable def ph0 (ref : HermLine J) (w : ((Σ k, J k) → ℂ) → ℝ) (x : M.Xc) : ℝ :=
  w (M.surj x).choose - Real.log (ref.h (M.surj x).choose)
variable {ref : HermLine J} {w : ((Σ k, J k) → ℂ) → ℝ} (P : PotentialCharts M.atlas)
open Classical in

noncomputable def ph (ref : HermLine J) (w : ((Σ k, J k) → ℂ) → ℝ) (x : M.Xc) : ℝ :=
  if x ∈ Yo M then ph0 M ref w x else limsup (ph0 M ref w) (𝓝[Yo M] x)
noncomputable def cj (x : M.Xc) : M.Xc := M.proj (conjVec (M.surj x).choose)
end LevelTowerAlt.Bdd


