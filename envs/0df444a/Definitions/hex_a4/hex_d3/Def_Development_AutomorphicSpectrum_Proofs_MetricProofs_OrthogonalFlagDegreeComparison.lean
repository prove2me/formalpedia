-- Prove2me | Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparison
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_OrthogonalFlagDegreeComparison
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:47:57.684617+00:00
-- url     : https://prove2.me/theorems/a4d3eff7-42d7-55fb-a92a-07c485c1994d
-- title:
--   Orthogonal Flag Degree Comparison
-- statement:
--   Definitions and structural lemmas for Orthogonal Flag Degree Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OrthogonalFlagDegreeComparison.lean

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_4d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeOrthogonalSumStatement
import Definitions.hex_c7.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublatticeStatement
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
namespace GlobalTheory.CompanionTheory.Ar.FlagPair
end GlobalTheory.CompanionTheory.Ar.FlagPair


