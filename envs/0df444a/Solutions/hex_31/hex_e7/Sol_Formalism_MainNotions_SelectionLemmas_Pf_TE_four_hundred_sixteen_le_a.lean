-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.four_hundred_sixteen_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:48.076056+00:00
-- url     : https://prove2.me/submissions/bf8fc4d8-d56f-4b84-9408-d788f8f23a20

import Definitions.hex_34.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SortGetDSpec
import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Theorems.hex_3c.hex_35.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_six_le_Ns
import Theorems.hex_72.hex_24.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_a_big

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hX : X.Hyp p K) : 416 ≤ X.a := by
  have h1 := a_big hX
  have h2 : (6 : ℝ) ≤ X.Ns := by exact_mod_cast six_le_Ns hX
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf.TE
