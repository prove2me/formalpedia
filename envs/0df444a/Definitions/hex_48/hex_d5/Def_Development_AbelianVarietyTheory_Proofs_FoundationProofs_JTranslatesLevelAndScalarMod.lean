-- Prove2me | Definitions.hex_48.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarMod
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarMod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:57.297166+00:00
-- url     : https://prove2.me/theorems/48d525d2-0bbc-48ab-bc18-56d6984f4774
-- title:
--   JTranslates Level And Scalar Mod
-- statement:
--   Definitions and structural lemmas for JTranslates Level And Scalar Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JTranslatesLevelAndScalarMod.lean

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_45.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSlTwoIntSmulOfFixesJK
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
namespace GlobalTheory.KZ.ES.Scal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.KZ.ES.Scal


