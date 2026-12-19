-- Prove2me | Definitions.hex_c2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBActDiagNatOneComm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBActDiagNatOneComm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:06:49.893222+00:00
-- url     : https://prove2.me/theorems/c2631706-a47a-5316-87d4-a6e525208bc9
-- title:
--   Gal BAct Diag Nat One Comm
-- statement:
--   Definitions and structural lemmas for Gal BAct Diag Nat One Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalBActDiagNatOneComm.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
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
open Matrix GlobalTheory.KZ
namespace GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.KZ


