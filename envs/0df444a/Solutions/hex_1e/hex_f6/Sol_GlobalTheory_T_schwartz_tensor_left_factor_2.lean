-- Prove2me | solution 2 for GlobalTheory.T.schwartz_tensor_left_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:04:12.218967+00:00
-- url     : https://prove2.me/submissions/7750ae6e-8e98-47f0-b3cb-303c8c5c9662

import Mathlib
import Definitions.hex_12.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactor
import Mathlib
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactorStatement
import Theorems.hex_13.hex_a1.Thm_GlobalTheory_SchwartzBox_exists_boxCLM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (κ κ' : Type) [Fintype κ] [Fintype κ'] (f₁ : SchwartzMap (κ → V) ℂ), ∃ T : SchwartzMap (κ' → V) ℂ →L[ℂ] SchwartzMap (κ ⊕ κ' → V) ℂ, ∀ f x, T f x = f₁ (x ∘ Sum.inl) * f (x ∘ Sum.inr) := by
  first | exact @GlobalTheory.SchwartzBox.exists_boxCLM | exact GlobalTheory.SchwartzBox.exists_boxCLM | (intros; apply GlobalTheory.SchwartzBox.exists_boxCLM <;> assumption)
end _root_.GlobalTheory.T
