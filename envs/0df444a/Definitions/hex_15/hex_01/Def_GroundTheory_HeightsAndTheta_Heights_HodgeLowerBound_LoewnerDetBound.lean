-- Prove2me | Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:28:49.292359+00:00
-- url     : https://prove2.me/theorems/1501c8c4-4a45-45ef-ad11-671ce13d8a10
-- title:
--   Loewner Det Bound
-- statement:
--   Definitions and structural lemmas for Loewner Det Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LoewnerDetBound.lean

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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open Matrix
open scoped MatrixOrder ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
end GroundTheory.Heights₂.Heights.LowerBoundFree


