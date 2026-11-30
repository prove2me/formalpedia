-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__map_comp_83d1e7a52a0b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:07.950368+00:00
-- url     : https://prove2.me/submissions/85214f12-88b6-4862-b28b-b4475e10a7ca

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (singularHomologyℤ n).map (f ≫ g)
      = (singularHomologyℤ n).map f ≫ (singularHomologyℤ n).map g :=
  (singularHomologyℤ n).map_comp f g
end SphereOddDegree
