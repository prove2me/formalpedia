-- Prove2me | solution 1 for SphereOddDegree.singularHomologyMap_eq_of_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:05:34.647486+00:00
-- url     : https://prove2.me/submissions/0c52af97-e132-4302-b7ee-7fe707bc99cf

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Theorems.hex_db.hex_f0.Thm_SphereOddDegree_singularHomologyMap_eq_of_singularChainHomotopy


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by
  obtain ⟨ch⟩ := prism H
  exact singularHomologyMap_eq_of_singularChainHomotopy ch n
end SphereOddDegree
