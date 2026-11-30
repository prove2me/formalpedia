-- Prove2me | solution 1 for NRR.NiceMV.eval_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:50:32.009919+00:00
-- url     : https://prove2.me/submissions/935031fe-d27f-4fb4-8b01-c61944d47c1d

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.eval x y = φ.evalMap (x, y) := rfl
end NRR.NiceMV
