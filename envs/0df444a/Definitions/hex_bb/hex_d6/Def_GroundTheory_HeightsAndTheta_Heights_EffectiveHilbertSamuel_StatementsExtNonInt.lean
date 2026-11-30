-- Prove2me | Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:06.046996+00:00
-- url     : https://prove2.me/theorems/bbd6627a-2cdd-5b6b-bfd1-05d1142677ed
-- title:
--   Statements Ext Non Int
-- statement:
--   Definitions and structural lemmas for Statements Ext Non Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtNonInt.lean

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
def ExtNonInt.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (m : ℕ) (ε : ℝ), 1 ≤ D → 0 < ε →
    ∀ u : Fin X.A.n → X.U → ℂ,
      (∀ k, ContinuousOn (u k ∘ (X.A.chart k).symm) (X.A.chart k).target) →
      (∀ k l, ∀ x ∈ (X.A.chart k).source ∩ (X.A.chart l).source,
        u k x = jac X.A k l x * X.L₂.g k l x * X.L.g k l x ^ m * u l x) →
      chartIntegral X.A (fun k y => ENNReal.ofReal (2 ^ D * ‖u k y‖ ^ 2 *
        Real.exp (-X.wt m k y) * extFactor D ε 0 (extEv Z k y))) < ⊤ →
      ∀ x ∈ Z.S, u (chartIdx X.A x) x = 0
end
end GroundTheory.Heights₂.Heights.EffectiveHS


