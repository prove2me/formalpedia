-- Prove2me | Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:02.080979+00:00
-- url     : https://prove2.me/theorems/9ca8e62d-d7bd-5ddc-a85c-53da0cdbbcd8
-- title:
--   Statements Cone Components
-- statement:
--   Definitions and structural lemmas for Statements Cone Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsConeComponents.lean

import Mathlib
import Definitions.hex_6b.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_MemMinimalPrimesOfMemFundCycleSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
def ConeIntegralComponents.Statement : Prop :=
  ∀ (n e : ℕ) (h : HermNorm n) (P : Ideal (MRing (PBlk n))) (u : Fin n → ℂ),
    IsArithVar P (e + 1) → (∀ W ∈ (fundCycle (complexFibreIdeal P)).support, linForm u ∉ W) →
      ∑ W ∈ (fundCycle (complexFibreIdeal P)).support, coneIntegral h W e (fsLog h u) =
        coneIntegral h (complexFibreIdeal P) e (fsLog h u)
end GroundTheory.Heights₂.Heights


