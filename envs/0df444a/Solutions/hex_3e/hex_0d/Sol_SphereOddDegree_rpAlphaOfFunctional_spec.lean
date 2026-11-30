-- Prove2me | solution 1 for SphereOddDegree.rpAlphaOfFunctional_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:03:08.873194+00:00
-- url     : https://prove2.me/submissions/8e3a1f9a-2e48-4bb8-b7df-5d0e8c337c82

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Theorems.hex_a7.hex_83.Thm_SphereOddDegree_kroneckerMap_surjective


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ)
    (g : homologyZMod2 (TopCat.of (RP n)) 1 →ₗ[ZMod 2] ZMod 2) :
    (kroneckerMap (TopCat.of (RP n)) 1).hom (rpAlphaOfFunctional n g) = g :=
  Classical.choose_spec (kroneckerMap_surjective (TopCat.of (RP n)) 1 g)
end SphereOddDegree
