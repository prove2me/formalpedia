-- Prove2me | Definitions.hex_d5.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationInvariantHermitianMetric
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationInvariantHermitianMetric
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:06.594712+00:00
-- url     : https://prove2.me/theorems/d539651f-d029-593b-853b-14489a27cd76
-- title:
--   Conjugation Invariant Hermitian Metric
-- statement:
--   Definitions and structural lemmas for Conjugation Invariant Hermitian Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugationInvariantHermitianMetric.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_e7.hex_1a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_X_line_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


