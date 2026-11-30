-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:08.812772+00:00
-- url     : https://prove2.me/submissions/c443b346-ed8e-4ab5-b5fa-ba8607333c2d

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_14.hex_35.Thm_SphereOddDegree_inducedOnRP_unique
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id


set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    inducedOnRP (ContinuousMap.id (Sphere n)) (isOddMap_id n)
      = ContinuousMap.id (RP n) := by
  symm
  apply inducedOnRP_unique (isOddMap_id n)
  intro x
  rfl
end SphereOddDegree
