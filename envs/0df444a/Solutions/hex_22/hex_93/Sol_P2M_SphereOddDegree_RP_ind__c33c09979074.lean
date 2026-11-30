-- Prove2me | solution 1 for P2M_SphereOddDegree_RP_ind__c33c09979074
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:25.342759+00:00
-- url     : https://prove2.me/submissions/2692141c-b3b8-4e14-ab16-43283efaa156

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace RP
theorem _root_.solution {n : ℕ} {motive : RP n → RP n → Prop}
    (h : ∀ x y : Sphere n, motive (proj n x) (proj n y)) (p q : RP n) :
    motive p q :=
  Quotient.inductionOn₂ p q h
end RP
end SphereOddDegree
