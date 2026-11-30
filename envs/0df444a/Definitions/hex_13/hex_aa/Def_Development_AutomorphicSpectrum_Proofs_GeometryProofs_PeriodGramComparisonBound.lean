-- Prove2me | Definitions.hex_13.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:02.892234+00:00
-- url     : https://prove2.me/theorems/13aa949d-89cf-5059-9f6f-1628f7da56e1
-- title:
--   Period Gram Comparison Bound
-- statement:
--   Definitions and structural lemmas for Period Gram Comparison Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramComparisonBound.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric
end GlobalTheory.CompanionTheory.Ar.HodgeMetric


