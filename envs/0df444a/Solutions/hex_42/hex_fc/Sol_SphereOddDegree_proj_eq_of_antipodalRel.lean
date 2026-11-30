-- Prove2me | solution 1 for SphereOddDegree.proj_eq_of_antipodalRel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:38.717858+00:00
-- url     : https://prove2.me/submissions/0e0aa3b1-d707-45c0-83f8-bb359fda3851

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
  {n : ℕ}
  {x y : Sphere n}
  (hxy : AntipodalRel x y) :
  proj n x = proj n y := by
  exact Quotient.sound hxy
end SphereOddDegree
