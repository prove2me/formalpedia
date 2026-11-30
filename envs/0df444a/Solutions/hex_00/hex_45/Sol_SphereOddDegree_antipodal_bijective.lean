-- Prove2me | solution 1 for SphereOddDegree.antipodal_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:24:59.733809+00:00
-- url     : https://prove2.me/submissions/c54259d6-1ef9-42c9-8d2b-b9ebf659d271

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    Function.Bijective (antipodal n : Sphere n → Sphere n) :=
  (antipodalHomeomorph n).bijective
end SphereOddDegree
