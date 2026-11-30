-- Prove2me | solution 1 for SphereOddDegree.IsOddMap.map_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:43.362943+00:00
-- url     : https://prove2.me/submissions/364013f6-44c2-40ed-bc29-903201615282

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace IsOddMap
theorem _root_.solution
    {n : ℕ} {f : C(Sphere n, Sphere n)} (hf : IsOddMap f) (x : Sphere n) :
    f (antipodal n x) = antipodal n (f x) :=
  hf x
end IsOddMap
end SphereOddDegree
