-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__map_congr_22a4fddafde2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:10.755548+00:00
-- url     : https://prove2.me/submissions/3b5cca3f-8862-4244-88f3-4245ac8c0cc0

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f = g) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by
  rw [h]
end SphereOddDegree
