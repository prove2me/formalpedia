-- Prove2me | solution 1 for GlobalTheory.FockSeq.wt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:59:53.148792+00:00
-- url     : https://prove2.me/submissions/e1374c90-d96d-4e68-9211-b72dc76e5ab7

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Theorems.hex_a2.hex_b7.Thm_GlobalTheory_FockSeq_mfact_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
namespace GlobalTheory.FockSeq
theorem _root_.solution (α : σ →₀ ℕ) : wt α ≠ 0 := by
  have h : 0 < Real.sqrt (mfact α : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (mfact_pos α))
  unfold wt
  exact_mod_cast h.ne'
end GlobalTheory.FockSeq
