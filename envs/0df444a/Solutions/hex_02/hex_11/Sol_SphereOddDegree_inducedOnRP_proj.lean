-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:31:08.133224+00:00
-- url     : https://prove2.me/submissions/30e4bff9-0d16-4759-aa33-b5cdf37cb259

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f)
  (x : Sphere n) :
  inducedOnRP f hf (proj n x) = proj n (f x) :=
  rfl
end SphereOddDegree
