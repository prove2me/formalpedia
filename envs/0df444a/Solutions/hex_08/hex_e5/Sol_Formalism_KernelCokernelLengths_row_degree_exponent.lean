-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.row_degree_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:24:05.793466+00:00
-- url     : https://prove2.me/submissions/0175e6a6-6b0a-4a1f-b124-86ef216d2aef

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_1b.hex_7a.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RowDegreeBound
import Definitions.hex_bb.hex_92.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ExpBound
import Definitions.hex_ac.hex_dd.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ExpRowD
import Theorems.hex_10.hex_db.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_expBound_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths
namespace Formalism.KernelCokernelLengths
theorem _root_.solution : ExpRowD := by
  intro ℓ hℓ h η S b a s₁ E e₂ hη hb ha hs hE he
  have key := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.expBound_statement ℓ hℓ h η S b a s₁ E e₂ hb ha hs hE he
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ2 : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
  have hη' : (2 * (η : ℝ)) ≤ h := by exact_mod_cast hη
  have hc : 32 * ((h + η : ℕ) : ℝ) / (ℓ : ℝ) ^ 2 ≤ 50 * (h : ℝ) / (ℓ : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ hℓ2.le
    push_cast
    nlinarith [(Nat.cast_nonneg η : (0 : ℝ) ≤ η)]
  linarith
end Formalism.KernelCokernelLengths
