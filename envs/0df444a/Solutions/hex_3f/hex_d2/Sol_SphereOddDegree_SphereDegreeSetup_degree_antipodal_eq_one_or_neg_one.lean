-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_antipodal_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:08:28.265463+00:00
-- url     : https://prove2.me/submissions/738fbf15-de7d-4dd9-8ac0-54f43b9d0d87

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_18.hex_33.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_one_or_neg_one


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    S.degree hn (antipodal n) = 1 ∨ S.degree hn (antipodal n) = -1 :=
  degreeOfIso_antipodal_eq_one_or_neg_one (S.orientation.iso n hn)
end SphereOddDegree.SphereDegreeSetup
