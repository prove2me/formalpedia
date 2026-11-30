-- Prove2me | solution 1 for SphereOddDegree.antipodal_comp_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:36:10.34527+00:00
-- url     : https://prove2.me/submissions/f3ac8920-121e-4f31-8f91-8c21c5e1e91c

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (antipodal n).comp (antipodal n) = ContinuousMap.id (Sphere n) := by
  ext x
  simp [antipodal]
end SphereOddDegree
