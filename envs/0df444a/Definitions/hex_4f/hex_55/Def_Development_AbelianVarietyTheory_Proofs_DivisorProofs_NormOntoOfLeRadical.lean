-- Prove2me | Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:44.223405+00:00
-- url     : https://prove2.me/theorems/4f5531c8-6e9d-4bc8-8c65-bdf8eba11def
-- title:
--   Norm Onto Of Le Radical
-- statement:
--   Definitions and structural lemmas for Norm Onto Of Le Radical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]
def NormOnto (σ : R →+* R) (I : Ideal R) : Prop :=
  ∀ u : R, σ u = u → (∃ v, u * v - 1 ∈ I) → ∃ x, x * σ x - u ∈ I
end GlobalTheory.NormSurjMod


