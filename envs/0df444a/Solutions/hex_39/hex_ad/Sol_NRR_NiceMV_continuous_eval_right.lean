-- Prove2me | solution 1 for NRR.NiceMV.continuous_eval_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:06.882819+00:00
-- url     : https://prove2.me/submissions/5e972db4-5b89-4c6a-bbea-3069ffc0651f

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) :
    Continuous fun x : X => φ.eval x SignedInterval.right :=
  φ.evalMap.continuous.comp (continuous_id.prodMk continuous_const)
end NRR.NiceMV
