-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_discreteTopology
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:19:31.494757+00:00
-- url     : https://prove2.me/submissions/59d5a9b3-895d-477b-b2ff-75b1b7f96bf1

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Theorems.hex_b9.hex_b7.Thm_SphereOddDegree_proj_fiber_finite


set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (q : RP n) :
    DiscreteTopology (proj n ⁻¹' {q} : Set (Sphere n)) :=
  have : Finite (proj n ⁻¹' {q} : Set (Sphere n)) := (proj_fiber_finite q).to_subtype
  inferInstance
end SphereOddDegree
