-- Prove2me | Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:50:40.363565+00:00
-- url     : https://prove2.me/theorems/b0c6caf9-c171-5ffe-bfaf-7e30951bb2a8
-- title:
--   Top Degree Comparison
-- statement:
--   Definitions and structural lemmas for Top Degree Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopDegreeComparison.lean

import Definitions.hex_3f.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantMultihomogeneous
import Definitions.hex_66.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopOccursInAtMostTwoSegments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section U
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}
end U
end Formalism.MainNotions.SelectionLemmas.Pf


