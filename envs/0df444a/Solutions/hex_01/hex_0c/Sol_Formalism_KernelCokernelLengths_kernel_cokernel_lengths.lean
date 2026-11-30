-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.kernel_cokernel_lengths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:57.594713+00:00
-- url     : https://prove2.me/submissions/e62c54a6-41a0-4bcf-a4c4-2a312102e75b

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_0f.hex_2f.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCoker
import Theorems.hex_b8.hex_9b.Thm_Formalism_KernelCokernelLengths_KernelCokernelLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.KerCoker := by
  intro O _ M _ _ hM f N hN
  exact Formalism.KernelCokernelLengths.KernelCokernelLemmas.main O M hM f N hN
end Formalism.KernelCokernelLengths
