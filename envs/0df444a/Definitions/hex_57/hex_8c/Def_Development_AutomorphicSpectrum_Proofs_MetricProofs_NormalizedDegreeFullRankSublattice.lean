-- Prove2me | Definitions.hex_57.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublattice
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:44.443122+00:00
-- url     : https://prove2.me/theorems/578c6422-7dfd-535a-be0f-2c21db6e109e
-- title:
--   Normalized Degree Full Rank Sublattice
-- statement:
--   Definitions and structural lemmas for Normalized Degree Full Rank Sublattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeFullRankSublattice.lean

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_38.hex_8c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeFullRankSubmoduleBounds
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
namespace GlobalTheory.CompanionTheory.Ar.IndexBound
end GlobalTheory.CompanionTheory.Ar.IndexBound


