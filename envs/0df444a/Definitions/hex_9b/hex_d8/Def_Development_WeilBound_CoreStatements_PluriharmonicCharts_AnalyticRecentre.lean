-- Prove2me | Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T21:17:23.376509+00:00
-- url     : https://prove2.me/theorems/9bd80a3e-5448-5fa4-9063-9d020d428614
-- title:
--   Analytic Recentre
-- statement:
--   Definitions and structural lemmas for Analytic Recentre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticRecentre.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end PositivityTheory.Xgp.c_bm_exists_local


