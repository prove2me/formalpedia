-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:46.642011+00:00
-- url     : https://prove2.me/submissions/9cfb8590-0ff0-45bb-8c35-ff5211ac43b5

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_c6.hex_43.Thm_SphereOddDegree_SphereOrientationPos_degree_comp
import Theorems.hex_bb.hex_03.Thm_SphereOddDegree_SphereOrientation_degree_comp


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (f g : C(Sphere n, Sphere n)) :
    S.degree hn (g.comp f) = S.degree hn g * S.degree hn f :=
  S.orientation.degree_comp hn f g
end SphereOddDegree.SphereDegreeSetup
