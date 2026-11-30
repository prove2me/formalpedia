-- Prove2me | Definitions.hex_63.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:29.384176+00:00
-- url     : https://prove2.me/theorems/63a2f11c-3cb4-59fe-9dc9-fa4800b4fa06
-- title:
--   Unitary Congruence Lift Lie Element
-- statement:
--   Definitions and structural lemmas for Unitary Congruence Lift Lie Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCongruenceLiftLieElement.lean

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GlobalTheory.CayleyUnit
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.CayleyUnit


