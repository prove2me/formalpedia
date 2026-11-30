-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.one_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:43:00.478199+00:00
-- url     : https://prove2.me/submissions/3a1cbc60-b80e-4ec9-a97e-0050e8dcbf06

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
open Filter
namespace Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
theorem _root_.solution (x : ℝ) (hx : 11 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
end Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
