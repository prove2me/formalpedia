-- Prove2me | Definitions.hex_e6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommonLevelSpanMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommonLevelSpanMultiple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:48.358371+00:00
-- url     : https://prove2.me/theorems/e61b9f27-bb24-53d2-b9fe-6268a84edc87
-- title:
--   Exists Common Level Span Multiple
-- statement:
--   Definitions and structural lemmas for Exists Common Level Span Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCommonLevelSpanMultiple.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Klm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
namespace GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.KZ


