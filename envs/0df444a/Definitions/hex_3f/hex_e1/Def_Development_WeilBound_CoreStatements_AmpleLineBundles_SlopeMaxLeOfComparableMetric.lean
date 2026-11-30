-- Prove2me | Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SlopeMaxLeOfComparableMetric
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_SlopeMaxLeOfComparableMetric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:10:47.123882+00:00
-- url     : https://prove2.me/theorems/3fe1f511-c645-5322-be0b-285a72d3782c
-- title:
--   Slope Max Le Of Comparable Metric
-- statement:
--   Definitions and structural lemmas for Slope Max Le Of Comparable Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SlopeMaxLeOfComparableMetric.lean

import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Definitions.hex_af.hex_11.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_StandardHermitianBundleSemistable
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


