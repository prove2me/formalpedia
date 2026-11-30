-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_encard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:05.116409+00:00
-- url     : https://prove2.me/submissions/d9981dd9-e647-44e4-826b-78c8b58e43ab

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber
import Theorems.hex_b8.hex_d8.Thm_SphereOddDegree_ne_neg_self


set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    (proj n ⁻¹' {proj n x}).encard = 2 := by
  rw [proj_fiber x]
  exact Set.encard_pair (ne_neg_self x)
end SphereOddDegree
