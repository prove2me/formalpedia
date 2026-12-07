-- Prove2me | solution 2 for SphereOddDegree.projMonodromyMulAction_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:33:11.961901+00:00
-- url     : https://prove2.me/submissions/77a7a753-116b-4f90-91f8-76257c73b7a8

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
theorem solution (n : ℕ) (x : RP n)
    (a : FundamentalGroup (RP n) x) (e : proj n ⁻¹' {x}) :
    (projMonodromyMulAction n x).toSMul.smul a e
      = projMonodromyPerm n (FundamentalGroup.toPath a) e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
