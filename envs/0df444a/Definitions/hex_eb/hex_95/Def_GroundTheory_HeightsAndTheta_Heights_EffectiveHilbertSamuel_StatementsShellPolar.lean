-- Prove2me | Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:26.711632+00:00
-- url     : https://prove2.me/theorems/eb95996d-afdd-5730-8fbe-dabc388ae3c2
-- title:
--   Statements Shell Polar
-- statement:
--   Definitions and structural lemmas for Statements Shell Polar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsShellPolar.lean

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
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory
noncomputable section
def ShellPolar.Statement : Prop :=
  ∀ (D : ℕ), 1 ≤ D → ∀ a b : ℝ, 0 < a → a ≤ b →
    ∫⁻ w in {w : Fin D → ℂ | a ≤ ∑ i, ‖w i‖ ^ 2 ∧ ∑ i, ‖w i‖ ^ 2 ≤ b},
        ENNReal.ofReal (((∑ i, ‖w i‖ ^ 2) ^ D)⁻¹) =
      ENNReal.ofReal (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (b / a))
end
end GroundTheory.Heights₂.Heights.EffectiveHS


