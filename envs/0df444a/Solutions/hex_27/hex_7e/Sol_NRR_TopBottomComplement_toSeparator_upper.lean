-- Prove2me | solution 1 for NRR.TopBottomComplement.toSeparator_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:51:44.910774+00:00
-- url     : https://prove2.me/submissions/823a400b-1010-4107-9c30-669ba23e0618

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement

set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}
namespace NRR.TopBottomComplement
theorem _root_.solution
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).upper = D.upper :=
  rfl
end NRR.TopBottomComplement
