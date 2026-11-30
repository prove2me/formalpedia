-- Prove2me | Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:40:48.873839+00:00
-- url     : https://prove2.me/theorems/a96b1ac7-e930-4a98-8c37-cc54cd2de151
-- title:
--   Int Num Off Blocks
-- statement:
--   Definitions and structural lemmas for Int Num Off Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


