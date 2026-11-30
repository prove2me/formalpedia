-- Prove2me | Definitions.hex_47.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndep
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:05:58.669889+00:00
-- url     : https://prove2.me/theorems/47650ac4-40d2-4639-b209-d24f90882bf3
-- title:
--   Primitive Element Powers Indep
-- statement:
--   Definitions and structural lemmas for Primitive Element Powers Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.HopfPrim
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A]
noncomputable def convPow (y : A →ₗ[k] k) : ℕ → (A →ₗ[k] k)
  | 0 => Coalgebra.counit
  | m + 1 => LinearMap.mul' k k ∘ₗ TensorProduct.map y (convPow y m) ∘ₗ Coalgebra.comul
end GlobalTheory.CompanionTheory.HopfPrim


