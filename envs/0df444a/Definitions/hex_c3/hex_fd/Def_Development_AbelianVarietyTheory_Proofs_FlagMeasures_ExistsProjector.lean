-- Prove2me | Definitions.hex_c3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProjector
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProjector
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:20.526388+00:00
-- url     : https://prove2.me/theorems/c3fdb4d6-eb31-4b61-8008-6e3aa8936bb5
-- title:
--   Exists Projector
-- statement:
--   Definitions and structural lemmas for Exists Projector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsProjector.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_3c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTraceOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.WittInt
section Form
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
end Form
end GlobalTheory.WittInt


