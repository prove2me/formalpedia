-- Prove2me | solution 2 for NRR.NiceMV.zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:06:14.606744+00:00
-- url     : https://prove2.me/submissions/c2b514c4-5424-42c0-be4f-6497e4a0409d

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.Zero x y ↔ φ.eval x y = 0 := by 
  exact Iff.rfl
