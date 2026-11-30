-- Prove2me | solution 1 for N4Code.swapVal12_idem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:16:23.865795+00:00
-- url     : https://prove2.me/submissions/eadf8455-c892-405f-a3ac-fb2a78767482

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (i : ℕ) : swapVal12 (swapVal12 i) = i := by
  by_cases h3 : i = 3 <;> by_cases h5 : i = 5 <;> simp [swapVal12, h3, h5]
end N4Code
