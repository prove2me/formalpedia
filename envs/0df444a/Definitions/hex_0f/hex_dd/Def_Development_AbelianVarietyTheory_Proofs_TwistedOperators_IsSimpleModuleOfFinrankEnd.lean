-- Prove2me | Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:19:05.101392+00:00
-- url     : https://prove2.me/theorems/0fddb48b-50c5-4afc-9358-885020319204
-- title:
--   Is Simple Module Of Finrank End
-- statement:
--   Definitions and structural lemmas for Is Simple Module Of Finrank End, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSimpleModuleOfFinrankEnd.lean

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Polynomial
open scoped Classical
namespace GlobalTheory.AbsIrrDescent
end GlobalTheory.AbsIrrDescent


