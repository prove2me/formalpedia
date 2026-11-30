-- Prove2me | Definitions.hex_78.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumTotalLoss
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumTotalLoss
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:27:08.419455+00:00
-- url     : https://prove2.me/theorems/7813df1b-f0f9-48d9-b7f4-f41c4cc66921
-- title:
--   Sum Total Loss
-- statement:
--   Definitions and structural lemmas for Sum Total Loss, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumTotalLoss.lean

import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
def sumEta (r : ℕ) (Y : ℝ) : ℝ := (1 - 5 / Y) * (1 - 1 / Y) * (1 - (r : ℝ) / (2 * Y))
section Main
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}
end Main
end Formalism.MainNotions.SelectionLemmas.Pf


