-- Prove2me | solution 2 for SphereOddDegree.projMonodromyEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:52.59074+00:00
-- url     : https://prove2.me/submissions/13d48617-c441-4a21-bde1-25a4cf3879b8

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
theorem solution (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {x}) :
    projMonodromyEquiv n γ e = projMonodromy n γ e := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold projMonodromyEquiv; try unfold projMonodromy; first | rfl | simp_all | ring | omega | grind | aesop)
