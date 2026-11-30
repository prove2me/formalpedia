-- Prove2me | Definitions.hex_24.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBCMult
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PBCMult
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:17:23.601853+00:00
-- url     : https://prove2.me/theorems/24656ac6-3e77-4495-a0d0-195ce04858fc
-- title:
--   PBCMult
-- statement:
--   Definitions and structural lemmas for PBCMult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBCMult.lean

import Mathlib
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_bc.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PReducedCutLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial IsLocalRing
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
noncomputable section
namespace BCMultProof
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end BCMultProof
open BCMultProof BaseChange
end
end GroundTheory.Heights₂.Heights.Inter


