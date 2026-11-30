-- Prove2me | Definitions.hex_26.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LawsAndChart
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LawsAndChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:44.350147+00:00
-- url     : https://prove2.me/theorems/267b3c97-19cf-56bb-bc98-a86635c278a2
-- title:
--   Laws And Chart
-- statement:
--   Definitions and structural lemmas for Laws And Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LawsAndChart.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaLawsUnitPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne GlobalTheory.MomN
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomN.PeriodData
variable {q : ℕ} [Fact q.Prime]
end GlobalTheory.MomN.PeriodData
namespace GlobalTheory.MomN
end GlobalTheory.MomN


