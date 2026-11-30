-- Prove2me | Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:12.631653+00:00
-- url     : https://prove2.me/theorems/0258c47b-45d8-488d-82e5-8be11ab46538
-- title:
--   Complete Integral Closure
-- statement:
--   Definitions and structural lemmas for Complete Integral Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/CompleteIntegralClosure.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
section Basis
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
end Basis
section Transfer
variable {R : Type*} [CommRing R]
end Transfer
section Idempotent
variable {B : Type*} [CommRing B]
def idemIter (x : B) : ℕ → B
  | 0 => x
  | n + 1 => 3 * idemIter x n ^ 2 - 2 * idemIter x n ^ 3
variable (J : Ideal B) [IsPrecomplete J B] [IsHausdorff J B]
end Idempotent
section IntegralClosure
variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
  (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Algebra 𝒪 L] [IsScalarTower 𝒪 K L]
include K
end IntegralClosure
end
end GroundTheory.Arith.Abelian


