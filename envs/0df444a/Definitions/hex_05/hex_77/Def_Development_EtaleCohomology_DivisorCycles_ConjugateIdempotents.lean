-- Prove2me | Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
-- name    : Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:57.138138+00:00
-- url     : https://prove2.me/theorems/057716b8-c286-5e54-8de3-5bc418ab0952
-- title:
--   Conjugate Idempotents
-- statement:
--   Definitions and structural lemmas for Conjugate Idempotents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ConjugateIdempotents.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
def Iso (A : Subalgebra C (Mat C N)) (q p : Mat C N) : Prop :=
  ∃ α ∈ A, ∃ β ∈ A, α * β = q ∧ β * α = p ∧ q * α * p = α ∧ p * β * q = β
end LateralTheory.DivDb.ConjugateIdempotents


