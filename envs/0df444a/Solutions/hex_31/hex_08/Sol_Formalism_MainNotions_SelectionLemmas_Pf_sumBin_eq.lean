-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sumBin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:16:57.939813+00:00
-- url     : https://prove2.me/submissions/bb4dd4bd-4a7f-44eb-a49f-800498ff5f7c

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (n : ℕ) : sumBin r K n = (((n + (r + K - 1)).choose (r + K - 1) : ℕ) : ℝ) := by
  unfold sumBin
  have : n + (r + K) - 1 = n + (r + K - 1) := Nat.add_sub_assoc (by have := NeZero.pos r; omega) n
  rw [this]
end Formalism.MainNotions.SelectionLemmas.Pf
