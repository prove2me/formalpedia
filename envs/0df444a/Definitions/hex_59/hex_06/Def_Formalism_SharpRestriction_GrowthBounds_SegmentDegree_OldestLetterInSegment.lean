-- Prove2me | Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:16:27.547446+00:00
-- url     : https://prove2.me/theorems/5906f06a-1df9-5366-a784-0c036c1888f2
-- title:
--   Oldest Letter In Segment
-- statement:
--   Definitions and structural lemmas for Oldest Letter In Segment, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/OldestLetterInSegment.lean

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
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
section Rows
variable {n' r : ℕ} [NeZero n'] [NeZero r]
open Classical in

def evL (F : Frames n' r) (j x : ℤ) : List ℤ := ((F.letters j).filter fun z => Even z ∧ z < x).sort (· ≤ ·)
end Rows
end Formalism.MainNotions.SelectionLemmas.Pf


