-- Prove2me | Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:06:54.207524+00:00
-- url     : https://prove2.me/theorems/6c481ab0-b7e1-53a6-9cb0-fcacbd3a01b3
-- title:
--   Exists Frob Eq Mul Field
-- statement:
--   Definitions and structural lemmas for Exists Frob Eq Mul Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFrobEqMulField.lean

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
namespace GlobalTheory.LangWitt
open Matrix
section Field
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
end Field
section Witt
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p
variable [IsAlgClosed k]
end Witt
end GlobalTheory.LangWitt


