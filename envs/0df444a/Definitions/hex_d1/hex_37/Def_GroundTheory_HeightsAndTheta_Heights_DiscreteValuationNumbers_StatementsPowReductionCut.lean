-- Prove2me | Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:19.199063+00:00
-- url     : https://prove2.me/theorems/d1376291-8b97-4a82-b310-f957c00c3dce
-- title:
--   Statements Pow Reduction Cut
-- statement:
--   Definitions and structural lemmas for Statements Pow Reduction Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/StatementsPowReductionCut.lean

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
namespace GroundTheory.Heights₂.Heights.NumbersDVR
universe u
section Lemmas
def PowSpanFinrankBounded.Statement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A],
    ringKrullDim A = 1 → ∀ I : Ideal A, ∃ e : ℕ, ∀ n : ℕ, (I ^ n).spanFinrank ≤ e
def PrincipalReductionOfBoundedGens.Statement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A),
    (∃ e : ℕ, ∀ n : ℕ, (I ^ n).spanFinrank ≤ e) →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ y ∈ I ^ k, ∃ n : ℕ, I ^ (n + k) = Ideal.span {y} * I ^ n
end Lemmas
section Examples
end Examples
end GroundTheory.Heights₂.Heights.NumbersDVR


