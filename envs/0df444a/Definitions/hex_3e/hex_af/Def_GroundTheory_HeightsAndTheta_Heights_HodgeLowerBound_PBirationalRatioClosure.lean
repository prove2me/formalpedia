-- Prove2me | Definitions.hex_3e.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBirationalRatioClosure
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBirationalRatioClosure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:11:53.780652+00:00
-- url     : https://prove2.me/theorems/3eaf03a3-90b8-4513-9d7b-d323922c8fe7
-- title:
--   PBirational Ratio Closure
-- statement:
--   Definitions and structural lemmas for PBirational Ratio Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean

import Mathlib
import Definitions.hex_29.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBirationalRatioClosure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace BirationalRatioClosure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end BirationalRatioClosure
end GroundTheory.Heights₂.Heights.LowerBoundFree


