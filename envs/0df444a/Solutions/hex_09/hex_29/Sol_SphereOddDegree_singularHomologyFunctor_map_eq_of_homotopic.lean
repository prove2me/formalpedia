-- Prove2me | solution 1 for SphereOddDegree.singularHomologyFunctor_map_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:54.913715+00:00
-- url     : https://prove2.me/submissions/8e4a7e95-0ad7-481a-84ab-29a98cd46170

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Theorems.hex_1d.hex_a1.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f
      = ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map g :=
  singularHomologyMap_eq_of_homotopic prism h n
end SphereOddDegree
