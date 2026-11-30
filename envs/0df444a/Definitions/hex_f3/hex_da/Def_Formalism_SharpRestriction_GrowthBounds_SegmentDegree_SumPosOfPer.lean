-- Prove2me | Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:42.231099+00:00
-- url     : https://prove2.me/theorems/f3da0e20-e9b5-5167-a3cb-7892858d69cb
-- title:
--   Sum Pos Of Per
-- statement:
--   Definitions and structural lemmas for Sum Pos Of Per, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumPosOfPer.lean

import Definitions.hex_78.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumTotalLoss
import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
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
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Geo
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}
end Geo
section GeoX
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) {L₁ N₁ : ℕ} (p K : ℕ)
end GeoX
end Formalism.MainNotions.SelectionLemmas.Pf


