-- Prove2me | solution 2 for SphereOddDegree.inducedOnRP_comp_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:50.248372+00:00
-- url     : https://prove2.me/submissions/5b1717b9-871d-4dab-b97a-d66c40b24c45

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
