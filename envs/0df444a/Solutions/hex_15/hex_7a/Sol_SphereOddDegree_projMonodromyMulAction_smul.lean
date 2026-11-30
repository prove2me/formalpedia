-- Prove2me | solution 1 for SphereOddDegree.projMonodromyMulAction_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:04:54.060992+00:00
-- url     : https://prove2.me/submissions/271ed4f1-a6e7-4dde-82da-25f57f023811

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (x : RP n)
    (a : FundamentalGroup (RP n) x) (e : proj n ⁻¹' {x}) :
    (projMonodromyMulAction n x).toSMul.smul a e
      = projMonodromyPerm n (FundamentalGroup.toPath a) e := rfl
end SphereOddDegree
