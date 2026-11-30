-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_image_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:21.397442+00:00
-- url     : https://prove2.me/submissions/87c69153-2691-428a-a6c8-bb7155da540d

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
import Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (x : Sphere n) :
    f '' (proj n ⁻¹' {proj n x}) = proj n ⁻¹' {inducedOnRP f hf (proj n x)} := by
  rw [proj_fiber x, inducedOnRP_comm f hf x, proj_fiber (f x), Set.image_pair, hf x]
end SphereOddDegree
