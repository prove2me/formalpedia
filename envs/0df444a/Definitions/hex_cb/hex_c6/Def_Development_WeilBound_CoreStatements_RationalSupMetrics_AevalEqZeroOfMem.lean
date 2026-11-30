-- Prove2me | Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalEqZeroOfMem
-- name    : Development_WeilBound_CoreStatements_RationalSupMetrics_AevalEqZeroOfMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:40:28.233164+00:00
-- url     : https://prove2.me/theorems/cbc6df6b-1a7d-5cbe-ac5f-adebc2b17a8b
-- title:
--   Aeval Eq Zero Of Mem
-- statement:
--   Definitions and structural lemmas for Aeval Eq Zero Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/AevalEqZeroOfMem.lean

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
namespace MultiProjectiveCoordinates
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end MultiProjectiveCoordinates


