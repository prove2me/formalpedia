-- Prove2me | Definitions.hex_42.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:08.084501+00:00
-- url     : https://prove2.me/theorems/42a5a028-874c-5a19-b0ba-9772a9dc9456
-- title:
--   Betti Kummer Relation Padic Add
-- statement:
--   Definitions and structural lemmas for Betti Kummer Relation Padic Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BettiKummerRelationPadicAdd.lean

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
namespace GlobalTheory.KZ.BettiB.Add
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.KZ.BettiB.Add


