-- Prove2me | solution 1 for SphereOddDegree.proj_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:53:47.796577+00:00
-- url     : https://prove2.me/submissions/b5ce06fe-34c7-4667-a1c7-4b152c3aa386

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    proj n (-x) = proj n x := by
  exact Quotient.sound (Or.inr rfl)
end SphereOddDegree
