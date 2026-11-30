-- Prove2me | solution 1 for SphereOddDegree.antipodal_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:56.406411+00:00
-- url     : https://prove2.me/submissions/5a3a4c50-e6da-46ce-8584-1afe4d15f287

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Theorems.hex_00.hex_45.Thm_SphereOddDegree_antipodal_bijective

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    Function.Surjective (antipodal n : Sphere n → Sphere n) :=
  (antipodal_bijective n).surjective
end SphereOddDegree
