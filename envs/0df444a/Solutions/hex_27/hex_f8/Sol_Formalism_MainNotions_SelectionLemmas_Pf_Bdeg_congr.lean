-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.Bdeg_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:14:00.43185+00:00
-- url     : https://prove2.me/submissions/7ff6a4bc-17dd-49fc-8b81-5dd8f3d90e7e

import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment
import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound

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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ) [NeZero K]
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (j : ℤ) {b b' : ℤ → ℕ} (x : ℤ) (h : b x = b' x) : X.Bdeg p K j b x = X.Bdeg p K j b' x := by
  unfold Dat.Bdeg
  rw [h]
end Formalism.MainNotions.SelectionLemmas.Pf
