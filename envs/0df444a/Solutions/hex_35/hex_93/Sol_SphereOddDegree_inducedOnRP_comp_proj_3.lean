-- Prove2me | solution 3 for SphereOddDegree.inducedOnRP_comp_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:47:03.434916+00:00
-- url     : https://prove2.me/submissions/ba402861-3043-4edf-b77e-907ebed64eb5

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  (inducedOnRP f hf).comp (proj n) = (proj n).comp f := by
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
  | (try unfold inducedOnRP; try unfold comp; try unfold proj; first | rfl | omega | ring | norm_num | simp_all | grind)
