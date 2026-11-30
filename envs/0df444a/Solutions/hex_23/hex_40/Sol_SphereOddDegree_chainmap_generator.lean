-- Prove2me | solution 1 for SphereOddDegree.chainmap_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:08.967054+00:00
-- url     : https://prove2.me/submissions/a1844820-e89f-476d-bfa4-2dc32374487b

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (n : ℕ) (τ : singularSimplices X n) :
    (Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) τ)
      ≫ ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).f n)
      = Sigma.ι (fun (_ : singularSimplices Y n) => ModuleCat.of R R)
          ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n)) τ) :=
  @SSet.ι_chainComplexMap_f (ModuleCat R) _ _ _ (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) (TopCat.toSSet.map f) (ModuleCat.of R R) n τ
end SphereOddDegree
