-- Prove2me | solution 1 for SphereOddDegree.isOddMap_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:41.89428+00:00
-- url     : https://prove2.me/submissions/1c174b9b-4e2e-4700-8abe-887a7cf69c19

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    IsOddMap (ContinuousMap.id (Sphere n)) := by
  intro x
  rfl
end SphereOddDegree
