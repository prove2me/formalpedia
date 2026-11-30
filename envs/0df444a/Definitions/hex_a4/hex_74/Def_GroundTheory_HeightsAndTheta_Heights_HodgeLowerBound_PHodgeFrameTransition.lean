-- Prove2me | Definitions.hex_a4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFrameTransition
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFrameTransition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:56.061898+00:00
-- url     : https://prove2.me/theorems/a4749d8c-e267-5f91-8795-dda285624741
-- title:
--   PHodge Frame Transition
-- statement:
--   Definitions and structural lemmas for PHodge Frame Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFrameTransition.lean

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace HodgeFrameTransition
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end HodgeFrameTransition
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


