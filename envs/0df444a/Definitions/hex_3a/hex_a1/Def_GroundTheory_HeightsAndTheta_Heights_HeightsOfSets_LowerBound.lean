-- Prove2me | Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:00:38.594017+00:00
-- url     : https://prove2.me/theorems/3aa17b03-05ac-404b-bca8-606a0dbdc6cc
-- title:
--   Lower Bound
-- statement:
--   Definitions and structural lemmas for Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
section Local
variable {K : Type*} [Field K] [NumberField K]
end Local
end
end GroundTheory.Heights₂.Heights


