-- Prove2me | Definitions.hex_bc.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuDegree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:38.927144+00:00
-- url     : https://prove2.me/theorems/bc86e561-94bf-5782-bd1a-f9880628029a
-- title:
--   PFlag Int Mu Degree
-- statement:
--   Definitions and structural lemmas for PFlag Int Mu Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuDegree.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
namespace FlagIntMuDegree
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
end FlagIntMuDegree
end GroundTheory.Heights₂.Heights.LowerBoundFree


