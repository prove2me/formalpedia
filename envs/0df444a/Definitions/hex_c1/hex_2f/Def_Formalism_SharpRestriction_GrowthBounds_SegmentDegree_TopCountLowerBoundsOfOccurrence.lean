-- Prove2me | Definitions.hex_c1.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopCountLowerBoundsOfOccurrence
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:35:06.227871+00:00
-- url     : https://prove2.me/theorems/c12f25cd-dbc3-5cb7-924b-e9633e31e1aa
-- title:
--   Top Count Lower Bounds Of Occurrence
-- statement:
--   Definitions and structural lemmas for Top Count Lower Bounds Of Occurrence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopCountLowerBoundsOfOccurrence.lean

import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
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
open Classical in

def LeadingLetterInAtMostTwoSegments : Prop :=
  ∀ (p n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K] (X : Dat n' r), X.Hyp p K → ∀ t : Fin n',
    ∑ j ∈ Finset.range X.F.J, ((X.F.letters (j : ℤ)).filter fun y => posOf n' y = t).card ≤ 2
section locP_coef_Lsh
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
end locP_coef_Lsh
end Formalism.MainNotions.SelectionLemmas.Pf


