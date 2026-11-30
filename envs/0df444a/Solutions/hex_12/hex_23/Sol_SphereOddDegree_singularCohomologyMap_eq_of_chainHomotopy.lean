-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyMap_eq_of_chainHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:05.305074+00:00
-- url     : https://prove2.me/submissions/0fb25daf-da43-44ca-aca4-477254a25501

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance

set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w
namespace SphereOddDegree
theorem _root_.solution
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map f)
                  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map g)) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op := by
  have cochainH := (((linearYoneda R (ModuleCat R)).obj M).mapHomotopy H.op)
  exact cochainH.homologyMap_eq n
end SphereOddDegree
