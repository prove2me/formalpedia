-- Prove2me | Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:41:02.274227+00:00
-- url     : https://prove2.me/theorems/b9a2a389-a2cb-49e2-abd4-7e5868fa4595
-- title:
--   Osc Weight
-- statement:
--   Definitions and structural lemmas for Osc Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/OscWeight.lean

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
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
def cutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - 8 * x)
def oscS (u : ℂ) : ℝ := Real.sin ((-1 / 2) * Real.log (‖u‖ ^ 2))
def oscW (u : ℂ) : ℝ := cutoff (‖u‖ ^ 2) * oscS u
end GroundTheory.Heights₂.Heights.LowerBoundFree.Taut


