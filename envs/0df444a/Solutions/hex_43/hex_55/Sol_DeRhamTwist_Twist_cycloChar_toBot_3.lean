-- Prove2me | solution 3 for DeRhamTwist.Twist.cycloChar_toBot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:38.986649+00:00
-- url     : https://prove2.me/submissions/9589486c-694c-4e5c-9f65-dd76ffd1a277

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cycloChar; try unfold toBot; try unfold chi0; first | rfl | ring | abel | norm_num | simp_all | grind)
