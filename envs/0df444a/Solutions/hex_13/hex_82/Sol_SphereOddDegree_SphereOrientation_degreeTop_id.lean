-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degreeTop_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:41:43.159918+00:00
-- url     : https://prove2.me/submissions/79a74c16-6e78-4fbb-b979-f9be56c37a99

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_4e.hex_fa.Thm_SphereOddDegree_degreeOfIsoTop_id
attribute [local simp] SphereOddDegree.degreeOfIsoTop_id



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution (n : ℕ) : o.degreeTop (𝟙 (TopCat.sphere.{0} n)) = 1 :=
  degreeOfIsoTop_id (o.iso n)
end SphereOddDegree.SphereOrientation
