-- Prove2me | solution 1 for P2M_SphereOddDegree_singularChain__map_comp_efef30583ae2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:50.194671+00:00
-- url     : https://prove2.me/submissions/eb687373-8a84-4a8e-a83b-c0ec5c6ed4b8

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularChainℤ.map (f ≫ g) = singularChainℤ.map f ≫ singularChainℤ.map g :=
  singularChainℤ.map_comp f g
end SphereOddDegree
