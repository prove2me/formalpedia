-- Prove2me | Definitions.hex_64.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsTildeVanish
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsTildeVanish
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T05:53:09.344275+00:00
-- url     : https://prove2.me/theorems/643a79f7-149d-44cc-8941-c9d26c1a1bfb
-- title:
--   Statements Tilde Vanish
-- statement:
--   Definitions and structural lemmas for Statements Tilde Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/StatementsTildeVanish.lean

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
def TildeVanish.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (Ω : Type w) [Field Ω] [Algebra S Ω] (N : ℕ)
    (x : Fin (N + 1) → Ω) (E : Type v) [AddCommGroup E] [Module Ω E] [Module S E]
    [IsScalarTower S Ω E] (M : FinGradedSub (S := S) (x := x) E),
    ∃ c₀ : ℤ, ∀ i : ℕ, 1 ≤ i → ∀ c : ℤ, c₀ ≤ c → Subsingleton ((M.tildeSys c).H i)
def tildeVanish_hyps (k : Type u) [Field k] : FinGradedSub (S := k) (x := lineX k) (RatFunc k) :=
  coordGraded k (lineX k)
end
end GroundTheory.Heights₂.Heights.Kleiman


