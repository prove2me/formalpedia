-- Prove2me | solution 2 for SphereOddDegree.inducedOnRP_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:23:00.191495+00:00
-- url     : https://prove2.me/submissions/eaeafe9c-bfc0-4568-9b00-5b49ceb347f7

import Mathlib
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f)
  (x : Sphere n) :
  inducedOnRP f hf (proj n x) = proj n (f x) := by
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
  | (try unfold inducedOnRP; try unfold proj; first | rfl | omega | ring | norm_num | simp_all | grind)
