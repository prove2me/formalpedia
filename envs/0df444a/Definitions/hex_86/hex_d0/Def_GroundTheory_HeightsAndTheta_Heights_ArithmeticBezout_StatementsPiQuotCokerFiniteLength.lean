-- Prove2me | Definitions.hex_86.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPiQuotCokerFiniteLength
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPiQuotCokerFiniteLength
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:57:12.105359+00:00
-- url     : https://prove2.me/theorems/86d06e13-f20f-429f-9bf0-66318f2d658d
-- title:
--   Statements Pi Quot Coker Finite Length
-- statement:
--   Definitions and structural lemmas for Statements Pi Quot Coker Finite Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsPiQuotCokerFiniteLength.lean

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
namespace GroundTheory.Heights₂.Heights
def quotToPiMinimalPrimes {B : Type*} [CommRing B] (J : Ideal B) :
    (B ⧸ J) →ₗ[B] ((P : J.minimalPrimes) → B ⧸ (P : Ideal B)) :=
  LinearMap.pi fun P => Submodule.factor P.2.1.2
def PiQuotCokerFiniteLength.Statement : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] (J : Ideal B),
    J.IsRadical →
    (∀ Q : Ideal B, Q.IsPrime → J ≤ Q → Q ∈ J.minimalPrimes ∨ Q = IsLocalRing.maximalIdeal B) →
      Function.Injective (quotToPiMinimalPrimes J) ∧
        IsFiniteLength B
          (((P : J.minimalPrimes) → B ⧸ (P : Ideal B)) ⧸ LinearMap.range (quotToPiMinimalPrimes J))
end GroundTheory.Heights₂.Heights


