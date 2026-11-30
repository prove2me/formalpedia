-- Prove2me | Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:03:58.865947+00:00
-- url     : https://prove2.me/theorems/a6c08e3e-6318-46f3-8808-f6257cc83d65
-- title:
--   Osc Mu Line Objects
-- statement:
--   Definitions and structural lemmas for Osc Mu Line Objects, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/OscMuLineObjects.lean

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
namespace OscLine
def oscRho (z : (Σ _ : Unit, Fin 2) → ℂ) : ℝ :=
  Real.exp (2 * Taut.oscW (z ⟨(), 1⟩ / z ⟨(), 0⟩))
def oscMuNorm (z : (Σ _ : Unit, Fin 2) → ℂ) : ℝ :=
  Real.sqrt (oscRho z) / Real.sqrt (‖z ⟨(), 0⟩‖ ^ 2 + oscRho z * ‖z ⟨(), 1⟩‖ ^ 2)
def oscMuLine : HermLine (PBlk 2) := hermOfFun (PBlk 2) (fun _ => -1) oscMuNorm
end OscLine
end GroundTheory.Heights₂.Heights.LowerBoundFree


