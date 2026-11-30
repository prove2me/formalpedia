-- Prove2me | Definitions.hex_49.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableUnitaryLeviBlockMap
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableUnitaryLeviBlockMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:42:04.858231+00:00
-- url     : https://prove2.me/theorems/49e94e65-a9fd-5115-b266-600f033c368c
-- title:
--   Exists Measurable Unitary Levi Block Map
-- statement:
--   Definitions and structural lemmas for Exists Measurable Unitary Levi Block Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableUnitaryLeviBlockMap.lean

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ inUJ isClosedEmbeddingMatrix)
noncomputable section
namespace GlobalTheory.LeviIso
end GlobalTheory.LeviIso


