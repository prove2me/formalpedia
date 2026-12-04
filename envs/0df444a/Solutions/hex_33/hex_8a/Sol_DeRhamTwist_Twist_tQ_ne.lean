-- Prove2me | solution 1 for DeRhamTwist.Twist.tQ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:06:53.083485+00:00
-- url     : https://prove2.me/submissions/b082e799-cef2-42e8-b624-9c6ab285cfa0

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
import Theorems.hex_d7.hex_f3.Thm_DeRhamTwist_Twist_tQ_eq
import Theorems.hex_6e.hex_e0.Thm_GroundTheory_PAdicHodge_algebraMap_tBdR_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DeRhamTwist DeRhamTwist.Twist
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst
variable {l : ℕ} [Fact l.Prime]
namespace DeRhamTwist.Twist
theorem _root_.solution : tQ l ≠ 0 := by
  rw [tQ_eq]
  exact algebraMap_tBdR_ne_zero
end DeRhamTwist.Twist
