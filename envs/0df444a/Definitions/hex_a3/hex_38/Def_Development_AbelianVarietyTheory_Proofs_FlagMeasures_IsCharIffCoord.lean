-- Prove2me | Definitions.hex_a3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:27:48.167393+00:00
-- url     : https://prove2.me/theorems/a338ddff-6df0-4bb3-8e6c-a778ec980fb9
-- title:
--   Is Char Iff Coord
-- statement:
--   Definitions and structural lemmas for Is Char Iff Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharIffCoord.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldInducedClassFunction
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
namespace GlobalTheory.GLm.IndChar
end GlobalTheory.GLm.IndChar


