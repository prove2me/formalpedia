-- Prove2me | solution 1 for SphereOddDegree.inducedOnTopHomology_comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:45:11.048285+00:00
-- url     : https://prove2.me/submissions/0729cb2d-2756-4d1f-bfc3-5840d6a3b0f7

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Theorems.hex_10.hex_a3.Thm_SphereOddDegree_inducedOnTopHomology_comp

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    inducedOnTopHomology (g.comp f)
      = inducedOnTopHomology g * inducedOnTopHomology f := by
  rw [inducedOnTopHomology_comp, End.mul_def]
end SphereOddDegree
