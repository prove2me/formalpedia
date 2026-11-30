-- Prove2me | Definitions.hex_97.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinear
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinear
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:38:44.671319+00:00
-- url     : https://prove2.me/theorems/9788d158-3411-400f-8a6d-d2851d808ea1
-- title:
--   Unitary JLie Coords Conj Linear
-- statement:
--   Definitions and structural lemmas for Unitary JLie Coords Conj Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJLieCoordsConjLinear.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.UnitaryCoords
open Formalism.REAL
end GlobalTheory.UnitaryCoords


