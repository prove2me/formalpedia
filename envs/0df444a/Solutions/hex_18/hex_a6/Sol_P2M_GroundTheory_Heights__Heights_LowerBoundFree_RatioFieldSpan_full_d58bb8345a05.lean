-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_full_d58bb8345a05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:30:51.16886+00:00
-- url     : https://prove2.me/submissions/dcb9ba7d-7a7f-4217-83d7-ac781b9e3d5d

import Mathlib
import Definitions.hex_2b.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRatioFieldSpan
import Definitions.hex_c3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRatioFieldSpan
import Theorems.hex_d7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_adjoin_le_5f56b0ca0e21

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
variable {F M : Type} [Field F] [Field M] [Algebra F M]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
theorem _root_.solution : RatioFieldSpan.Statement := by
  intro F M _ _ _ I J u w v v' hspan hv hv' hv0 hv'0
  apply le_antisymm
  · apply adjoin_le w u v' v
    · intro i
      rw [← hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [← hspan]; exact hv
    · exact hv'0
    · exact hv0
  · apply adjoin_le u w v v'
    · intro j
      rw [hspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    · exact hv'
    · exact hv0
    · exact hv'0
end GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
