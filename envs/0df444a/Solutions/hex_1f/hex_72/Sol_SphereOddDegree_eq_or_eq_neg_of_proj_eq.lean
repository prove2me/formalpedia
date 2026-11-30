-- Prove2me | solution 1 for SphereOddDegree.eq_or_eq_neg_of_proj_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:36.691714+00:00
-- url     : https://prove2.me/submissions/67968cfc-3f61-450e-a6fb-543f3c1536ba

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_4f.hex_a4.Thm_SphereOddDegree_proj_eq_iff

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {x y : Sphere n}
    (h : proj n y = proj n x) : y = x ∨ y = -x :=
  proj_eq_iff.mp h
end SphereOddDegree
