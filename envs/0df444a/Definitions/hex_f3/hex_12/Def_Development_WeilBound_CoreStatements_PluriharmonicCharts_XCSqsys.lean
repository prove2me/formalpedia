-- Prove2me | Definitions.hex_f3.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSqsys
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSqsys
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T04:14:05.842508+00:00
-- url     : https://prove2.me/theorems/f312ff9e-de9f-5c24-bd7c-f932542499ff
-- title:
--   XCSqsys
-- statement:
--   Definitions and structural lemmas for XCSqsys, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCSqsys.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_82.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystemStatement
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijectiveStatement
import Definitions.hex_3e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersection
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
import Definitions.hex_66.hex_99.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSwap
import Definitions.hex_34.hex_71.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWSec
import Definitions.hex_34.hex_f4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_WCoZero
import Definitions.hex_f8.hex_1a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapAevalInt
import Definitions.hex_08.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapsToTwoFlagFramesOrthogonalOfIsometry
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
namespace PositivityTheory.Xgp.c_sqsys
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d}
  {Cv : FlagCover M' M}
end PositivityTheory.Xgp.c_sqsys


