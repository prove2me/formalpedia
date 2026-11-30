-- Prove2me | solution 1 for SphereOddDegree.cohomologyZMod2_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:44:45.892259+00:00
-- url     : https://prove2.me/submissions/c8cc815c-68d7-44b5-8cbf-41658cf849ce

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n = (singularCohomologyZMod2 n).obj (Opposite.op X) := rfl
end SphereOddDegree
