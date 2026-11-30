-- Prove2me | Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
-- name    : Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:49.870055+00:00
-- url     : https://prove2.me/theorems/b41b454f-ef17-45e7-a1d4-f557a283b7eb
-- title:
--   Minor C
-- statement:
--   Definitions and structural lemmas for Minor C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
end PositivityTheory.CompleteLocalMinorRing.Minor


