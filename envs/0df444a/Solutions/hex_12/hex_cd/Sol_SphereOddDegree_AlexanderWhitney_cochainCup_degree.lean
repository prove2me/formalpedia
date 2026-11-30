-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.cochainCup_degree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:15:24.342913+00:00
-- url     : https://prove2.me/submissions/01e31b3e-6dd1-46a1-acf5-c6eae7b2af0a

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) :
    (p + q) + 1 = (p + 1) + q ∧ (p + q) + 1 = p + (q + 1) :=
  ⟨(aw_degree_left_succ p q).symm, (aw_degree_right_succ p q).symm⟩
end SphereOddDegree.AlexanderWhitney
