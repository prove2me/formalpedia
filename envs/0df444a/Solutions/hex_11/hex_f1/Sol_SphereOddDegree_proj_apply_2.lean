-- Prove2me | solution 2 for SphereOddDegree.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:30.233504+00:00
-- url     : https://prove2.me/submissions/a6ec9c31-5ac2-4807-8080-cb61d147676b

import Mathlib
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution {n : ℕ} (x : Sphere n) :
    proj n x = Quotient.mk' x := by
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
  | (try unfold proj; try unfold Quotient.mk; first | rfl | simp_all | ring | omega | grind | aesop)
