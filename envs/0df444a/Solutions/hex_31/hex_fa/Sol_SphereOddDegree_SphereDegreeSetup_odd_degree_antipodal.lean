-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.odd_degree_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:08:34.193668+00:00
-- url     : https://prove2.me/submissions/5b890b1b-236a-47ee-8515-d22405fa585e

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_c6.hex_ab.Thm_SphereOddDegree_odd_degreeOfIso_antipodal


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    Odd (S.degree hn (antipodal n)) :=
  odd_degreeOfIso_antipodal (S.orientation.iso n hn)
end SphereOddDegree.SphereDegreeSetup
