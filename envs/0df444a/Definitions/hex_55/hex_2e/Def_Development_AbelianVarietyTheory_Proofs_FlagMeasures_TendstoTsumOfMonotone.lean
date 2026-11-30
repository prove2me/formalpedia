-- Prove2me | Definitions.hex_55.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoTsumOfMonotone
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoTsumOfMonotone
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:52:19.43231+00:00
-- url     : https://prove2.me/theorems/552e2635-47ad-5b8f-8ab0-a6b5b6198c44
-- title:
--   Tendsto Tsum Of Monotone
-- statement:
--   Definitions and structural lemmas for Tendsto Tsum Of Monotone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoTsumOfMonotone.lean

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_91.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensitiesStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Filter Topology
namespace GlobalTheory.GaussMean.Limit
end GlobalTheory.GaussMean.Limit


