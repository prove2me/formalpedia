-- Prove2me | Definitions.hex_03.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebra
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:26.247428+00:00
-- url     : https://prove2.me/theorems/035c4354-caf2-4f2c-9a46-a41009eabd3e
-- title:
--   Exists Idempotent Lift Adic Complete Free Algebra
-- statement:
--   Definitions and structural lemmas for Exists Idempotent Lift Adic Complete Free Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
namespace GlobalTheory.IdemNewton
variable {A : Type} [CommRing A] {Λ : Type} [Ring Λ] [Algebra A Λ]
end GlobalTheory.IdemNewton


