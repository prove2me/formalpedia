-- Prove2me | Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:35:05.941038+00:00
-- url     : https://prove2.me/theorems/e638ca75-3429-4400-8ec3-5bff54424215
-- title:
--   Nn Defs
-- statement:
--   Definitions and structural lemmas for Nn Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
namespace UpperTheory.V.Ws
def Pins (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (I : Subgroup G) (S : Set G) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R], (l : R) = 0 → ∀ ψ : G →* Rˣ,
    AdicCont (maximalIdeal R) (fun g => ((ψ g : Rˣ) : R)) → (∀ g ∈ I, ((ψ g : Rˣ) : R) - 1 ∈ maximalIdeal R) →
    (∀ g ∈ S, ψ g = 1) → ∀ g ∈ I, ψ g = 1
end UpperTheory.V.Ws


