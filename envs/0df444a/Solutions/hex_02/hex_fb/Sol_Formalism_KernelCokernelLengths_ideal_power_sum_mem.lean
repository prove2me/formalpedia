-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.ideal_power_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:58:23.458029+00:00
-- url     : https://prove2.me/submissions/e3bfead6-4cb3-4dfa-9e8e-541422cce073

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_22.hex_0b.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_IdealPowerSumMem
import Theorems.hex_25.hex_40.Thm_Formalism_KernelCokernelLengths_IdealPowerSumLemmas_add_pow_mem_span_pow_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.QPow := by
  intro R _ π₀ ℓ A r
  exact Formalism.KernelCokernelLengths.IdealPowerSumLemmas.add_pow_mem_span_pow_pow R π₀ ℓ A r
end Formalism.KernelCokernelLengths
