-- Prove2me | solution 1 for SphereOddDegree.antipodal_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:55.843074+00:00
-- url     : https://prove2.me/submissions/32d08bf8-4558-415f-95a9-eb34122136d4

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Theorems.hex_00.hex_45.Thm_SphereOddDegree_antipodal_bijective

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    Function.Injective (antipodal n : Sphere n → Sphere n) :=
  (antipodal_bijective n).injective
end SphereOddDegree
