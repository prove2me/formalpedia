-- Prove2me | solution 2 for DeRhamTwist.Twist.cycloChar_toBot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:01:04.441298+00:00
-- url     : https://prove2.me/submissions/bc992a65-2aea-45bd-a1b7-3a233b9ae6ee

import Definitions.hex_db.hex_53.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamPlusCondition_IsDRPlus
import Definitions.hex_47.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DeRhamPotentiallySemistable_DeRhamTwists_ContinuousCyclotomicCharacter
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
theorem solution (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) :
    cycloChar ⊥ (toBot g) = chi0 l g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
