-- Prove2me | Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:47:54.682988+00:00
-- url     : https://prove2.me/theorems/77545b1c-9f87-5674-8431-adc56ee47766
-- title:
--   PLocal Shell
-- statement:
--   Definitions and structural lemmas for PLocal Shell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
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
open MeasureTheory Set Filter Topology
noncomputable section
def localShellSq {D : ℕ} (u : Fin D → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2
end
end GroundTheory.Heights₂.Heights.EffectiveHS


