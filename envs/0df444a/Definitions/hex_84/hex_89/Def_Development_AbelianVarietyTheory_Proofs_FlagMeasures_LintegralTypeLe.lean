-- Prove2me | Definitions.hex_84.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTypeLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTypeLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:55:08.261068+00:00
-- url     : https://prove2.me/theorems/848994b0-edc6-5cbc-aa1f-939d812e8a9f
-- title:
--   Lintegral Type Le
-- statement:
--   Definitions and structural lemmas for Lintegral Type Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralTypeLe.lean

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.FlagPush
open GlobalTheory.FlagMeas
end GlobalTheory.FlagPush


