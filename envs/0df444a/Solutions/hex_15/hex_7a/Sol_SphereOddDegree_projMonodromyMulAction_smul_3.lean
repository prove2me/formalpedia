-- Prove2me | solution 3 for SphereOddDegree.projMonodromyMulAction_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:13.419163+00:00
-- url     : https://prove2.me/submissions/4f5c2089-99fe-4a59-9bf2-901393cc4231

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold projMonodromyMulAction; try unfold toSMul.smul; try unfold projMonodromyPerm; first | rfl | omega | ring | norm_num | simp_all | grind)
