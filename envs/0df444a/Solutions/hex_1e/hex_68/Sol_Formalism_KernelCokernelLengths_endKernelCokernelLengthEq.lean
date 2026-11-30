-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.endKernelCokernelLengthEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:59.202948+00:00
-- url     : https://prove2.me/submissions/4e1f0404-526a-4c2c-bc6b-cf15d0a34d80

import Definitions.hex_36.hex_ed.Def_Formalism_JumpKernelCokernel_KerCokerEq
import Definitions.hex_c0.hex_63.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_KerCokerEq
import Theorems.hex_00.hex_47.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.KernelCokernelLengths
theorem _root_.solution : Formalism.KernelCokernelLengths.KerCokerEq :=
  fun O _ M _ _ hM f => Formalism.KernelCokernelLengths.KernelCokernelEqualityLemmas.main O M hM f
end Formalism.KernelCokernelLengths
