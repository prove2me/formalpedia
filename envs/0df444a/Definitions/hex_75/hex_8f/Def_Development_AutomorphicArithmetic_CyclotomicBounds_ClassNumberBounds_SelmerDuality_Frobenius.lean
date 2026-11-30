-- Prove2me | Definitions.hex_75.hex_8f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_Frobenius
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_Frobenius
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:42.713771+00:00
-- url     : https://prove2.me/theorems/758f7dbe-904b-56a4-8956-02f9fabd731f
-- title:
--   Frobenius
-- statement:
--   Definitions and structural lemmas for Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/Frobenius.lean

import Definitions.hex_41.hex_9e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_PerfCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Selmer
open Matrix Module
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
def IsFrobeniusForm (θ : R →ₗ[S] S) : Prop :=
  Function.Bijective ((LinearMap.mul S R).compr₂ θ)
example : IsFrobeniusForm (LinearMap.id : S →ₗ[S] S) := by
  refine ⟨fun a b h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, ?_⟩⟩
  ext
  simp
end KStar.Selmer


