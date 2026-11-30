-- Prove2me | solution 1 for NRR.NiceMV.zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:23.906138+00:00
-- url     : https://prove2.me/submissions/3672f7a8-2d3b-414c-943c-675305d6a85c

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.Zero x y ↔ φ.eval x y = 0 := Iff.rfl
end NRR.NiceMV
