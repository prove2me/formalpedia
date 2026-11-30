-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_antipodal_eq_neg_one_pow_of_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:09:52.365906+00:00
-- url     : https://prove2.me/submissions/d6cd05cb-da3f-41e9-b28b-a1491ad94fa5

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_5e.hex_fb.Thm_SphereOddDegree_degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (h : DegreeEqAmbientDet (S.orientation.iso n hn)) :
    S.degree hn (antipodal n) = (-1) ^ (n + 1) :=
  degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det (S.orientation.iso n hn) h
end SphereOddDegree.SphereDegreeSetup
