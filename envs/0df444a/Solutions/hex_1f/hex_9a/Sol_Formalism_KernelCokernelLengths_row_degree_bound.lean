-- Prove2me | solution 1 for Formalism.KernelCokernelLengths.row_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:49.838986+00:00
-- url     : https://prove2.me/submissions/be272124-5aa4-431f-a1b8-447ad17f22a6

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_1b.hex_7a.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RowDegreeBound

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
theorem _root_.solution : RowD := by
  unfold RowD
  intro h h1 η hη
  have key : 32 * (h1 + η) ≤ 50 * h1 := by omega
  gcongr ?_ / _
  exact_mod_cast key
end Formalism.KernelCokernelLengths
