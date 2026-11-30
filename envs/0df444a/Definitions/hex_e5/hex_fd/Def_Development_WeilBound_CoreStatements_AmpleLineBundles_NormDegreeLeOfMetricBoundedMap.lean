-- Prove2me | Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:51:48.316666+00:00
-- url     : https://prove2.me/theorems/e5fd9215-0b43-53fe-bfda-442502030400
-- title:
--   Norm Degree Le Of Metric Bounded Map
-- statement:
--   Definitions and structural lemmas for Norm Degree Le Of Metric Bounded Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeLeOfMetricBoundedMap.lean

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_ad.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PNormComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
namespace CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
end CoverDenseAlt


