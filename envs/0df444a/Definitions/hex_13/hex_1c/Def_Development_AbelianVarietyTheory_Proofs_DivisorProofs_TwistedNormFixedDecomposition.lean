-- Prove2me | Definitions.hex_13.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecomposition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:19.835386+00:00
-- url     : https://prove2.me/theorems/131c417b-c0ff-4bef-bb01-4afa90bab01a
-- title:
--   Twisted Norm Fixed Decomposition
-- statement:
--   Definitions and structural lemmas for Twisted Norm Fixed Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormFixedDecomposition.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
namespace GlobalTheory.TwistStab
variable {H : Type} [Group H]
def iterComap (T : H →* H) (K : Subgroup H) (n : ℕ) : Subgroup H :=
  (fun C : Subgroup H => C.comap T)^[n] K
end GlobalTheory.TwistStab


