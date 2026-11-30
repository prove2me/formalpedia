-- Prove2me | Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:39:44.784781+00:00
-- url     : https://prove2.me/theorems/e757e88f-0fce-54d9-9cd0-d7a73433ee0f
-- title:
--   FSScaled
-- statement:
--   Definitions and structural lemmas for FSScaled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FSScaled.lean

import Mathlib
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K]
def fsScaled (ι : K → Type) [∀ k, Fintype (ι k)] (C : ℝ) : HermLine ι :=
  HermLine.constShift (fsH ι) (-Real.log C)
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


