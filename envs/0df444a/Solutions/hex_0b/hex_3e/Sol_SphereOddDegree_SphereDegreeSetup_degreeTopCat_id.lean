-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degreeTopCat_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:12.589099+00:00
-- url     : https://prove2.me/submissions/6eecdd30-8ada-4dcf-af15-c0d5e0ae7942

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_4e.hex_fa.Thm_SphereOddDegree_degreeOfIsoTop_id
attribute [local simp] SphereOddDegree.degreeOfIsoTop_id



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    S.degreeTopCat hn (𝟙 (TopCat.sphere.{0} n)) = 1 :=
  degreeOfIsoTop_id (S.orientation.iso n hn)
end SphereOddDegree.SphereDegreeSetup
