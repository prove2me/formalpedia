-- Prove2me | Definitions.hex_e5.hex_0d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T23:45:01.475431+00:00
-- url     : https://prove2.me/theorems/e50d68cf-33ff-521f-a5f5-fc775a2324a7
-- title:
--   Pull Deg Some
-- statement:
--   Definitions and structural lemmas for Pull Deg Some, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
namespace PositivityTheory.Xgp.c_algsq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def κ₁ (k₀ : K) (k : K) : Option K := if k = k₀ then none else some k
end PositivityTheory.Xgp.c_algsq


