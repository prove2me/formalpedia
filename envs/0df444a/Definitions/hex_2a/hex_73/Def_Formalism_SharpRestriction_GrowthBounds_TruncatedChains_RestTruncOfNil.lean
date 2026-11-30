-- Prove2me | Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:25.383706+00:00
-- url     : https://prove2.me/theorems/2a73902e-c0d7-5b60-9625-3fdc8b83a6a8
-- title:
--   Rest Trunc Of Nil
-- statement:
--   Definitions and structural lemmas for Rest Trunc Of Nil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
section Gen
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
end Gen
def RestTrunc : Prop :=
  ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ)
    (E : GLOps n K V), IsGLRep E → ∀ a b : Fin n, a ≠ b → ∀ c T T' : ℕ, Module.finrank K V ≤ T →
      Module.finrank K V ≤ T' → pf E a b c T = pf E a b c T'
section Tens
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def tensOps (E : GLOps n K V) : GLOps n K (Fin n → V) := fun x y =>
  LinearMap.pi fun i => E x y ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V) +
    if i = x then (LinearMap.proj y : (Fin n → V) →ₗ[K] V) else 0
end Tens
end Formalism.MainNotions.G.ExtremalProjector


