-- Prove2me | solution 2 for SphereOddDegree.cohomologyZMod2_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:50.186957+00:00
-- url     : https://prove2.me/submissions/ec20d9ba-03b3-4ba9-a133-f198a2f76e33

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
theorem solution (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n = (singularCohomologyZMod2 n).obj (Opposite.op X) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
