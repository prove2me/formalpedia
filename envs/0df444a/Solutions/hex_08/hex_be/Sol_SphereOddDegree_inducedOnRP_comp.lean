-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:14.495209+00:00
-- url     : https://prove2.me/submissions/c40cd479-e248-4ce3-a8c6-fa6ef0a9594e

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
import Theorems.hex_14.hex_35.Thm_SphereOddDegree_inducedOnRP_unique

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {n : ℕ}
    {f g : C(Sphere n, Sphere n)}
    (hf : IsOddMap f)
    (hg : IsOddMap g) :
    (inducedOnRP g hg).comp (inducedOnRP f hf)
      = inducedOnRP (g.comp f) (hg.comp hf) := by
  apply inducedOnRP_unique (hg.comp hf)
  intro x
  show (inducedOnRP g hg) ((inducedOnRP f hf) (proj n x)) = proj n (g (f x))
  rw [inducedOnRP_comm f hf x, inducedOnRP_comm g hg (f x)]
end SphereOddDegree
