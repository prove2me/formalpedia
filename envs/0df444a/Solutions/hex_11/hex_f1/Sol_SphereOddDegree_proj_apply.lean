-- Prove2me | solution 1 for SphereOddDegree.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:33:18.949896+00:00
-- url     : https://prove2.me/submissions/2d0ff481-aac6-4b46-bf34-bd40b3f6d3f8

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    proj n x = Quotient.mk' x :=
  rfl
end SphereOddDegree
