-- Prove2me | Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:49:38.472254+00:00
-- url     : https://prove2.me/theorems/87dcee0f-e028-5496-a332-f04313c027f5
-- title:
--   Cont Diff At Ball Pot
-- statement:
--   Definitions and structural lemmas for Cont Diff At Ball Pot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ContDiffAtBallPot.lean

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
end SheetDecomposition


