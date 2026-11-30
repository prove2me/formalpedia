-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degreeTop_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:16.505881+00:00
-- url     : https://prove2.me/submissions/066906b6-3fbf-49bd-8f3d-e64d7a8c9f46

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_c6.hex_07.Thm_SphereOddDegree_degreeOfIsoTop_eq_of_homotopic

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ}
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : ContinuousMap.Homotopic g.hom h.hom) :
    o.degreeTop g = o.degreeTop h :=
  degreeOfIsoTop_eq_of_homotopic prism (o.iso n) H
end SphereOddDegree.SphereOrientation
