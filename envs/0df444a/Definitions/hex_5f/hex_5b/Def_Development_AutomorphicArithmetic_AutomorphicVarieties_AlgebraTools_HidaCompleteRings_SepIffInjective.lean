-- Prove2me | Definitions.hex_5f.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:24.614359+00:00
-- url     : https://prove2.me/theorems/5f5b5e3f-9713-461e-a967-ae39a541898b
-- title:
--   Sep Iff Injective
-- statement:
--   Definitions and structural lemmas for Sep Iff Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/SepIffInjective.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {O R K : Type*} [CommRing O] [CommRing R] [CommRing K] [Algebra O R] [Algebra O K]
def Sep (Y : Set (R →ₐ[O] K)) : Prop := ∀ f : R, (∀ y ∈ Y, y f = 0) → f = 0
def kerPt [IsDomain K] (y : R →ₐ[O] K) : PrimeSpectrum R := ⟨RingHom.ker y, RingHom.ker_isPrime y⟩
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite


