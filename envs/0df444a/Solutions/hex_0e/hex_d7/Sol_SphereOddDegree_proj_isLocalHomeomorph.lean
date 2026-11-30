-- Prove2me | solution 1 for SphereOddDegree.proj_isLocalHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:24.838136+00:00
-- url     : https://prove2.me/submissions/022c9b76-502a-4d02-bdbd-fae0474f4a58

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap

set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    IsLocalHomeomorph (proj n : Sphere n → RP n) :=
  (proj_isCoveringMap n).isLocalHomeomorph
end SphereOddDegree
