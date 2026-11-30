-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.posOf_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:41.372311+00:00
-- url     : https://prove2.me/submissions/a5b55dc6-faa7-43e4-8713-cb2294b02da9

import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation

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
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (x m : ℤ) : posOf n' (x + m * n') = posOf n' x := by
  unfold posOf
  congr 2
  rw [Int.add_mul_emod_self_right]
end Formalism.MainNotions.SelectionLemmas.Pf
