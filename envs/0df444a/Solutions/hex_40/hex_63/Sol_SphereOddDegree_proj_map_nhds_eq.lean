-- Prove2me | solution 1 for SphereOddDegree.proj_map_nhds_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:17:27.699562+00:00
-- url     : https://prove2.me/submissions/10442082-f680-4960-a2e6-3c7311d1d144

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Theorems.hex_0e.hex_d7.Thm_SphereOddDegree_proj_isLocalHomeomorph

set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    Filter.map (proj n) (nhds x) = nhds (proj n x) :=
  (proj_isLocalHomeomorph n).map_nhds_eq x
end SphereOddDegree
