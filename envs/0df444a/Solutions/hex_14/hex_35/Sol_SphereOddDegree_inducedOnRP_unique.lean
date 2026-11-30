-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:59:36.283607+00:00
-- url     : https://prove2.me/submissions/717c7f51-6d71-42c7-8859-494d407a662c

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
attribute [local ext] SphereOddDegree.RP.hom_ext

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
  {n : ℕ}
  {f : C(Sphere n, Sphere n)}
  (hf : IsOddMap f)
  {g : C(RP n, RP n)}
  (hg : ∀ x : Sphere n, g (proj n x) = proj n (f x)) :
  g = inducedOnRP f hf :=
  RP.hom_ext (fun x => (hg x).trans (inducedOnRP_comm f hf x).symm)
end SphereOddDegree
