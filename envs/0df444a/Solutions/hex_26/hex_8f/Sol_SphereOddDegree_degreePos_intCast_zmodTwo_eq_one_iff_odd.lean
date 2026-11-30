-- Prove2me | solution 1 for SphereOddDegree.degreePos_intCast_zmodTwo_eq_one_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:35:52.69389+00:00
-- url     : https://prove2.me/submissions/57ecec39-5829-49b5-86ab-421e4c1001d9

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    ((degreePos o hn f : ZMod 2) = 1) ↔ Odd (degreePos o hn f) :=
  degreeOfIso_intCast_zmodTwo_eq_one_iff_odd (o.iso n hn) f
end SphereOddDegree
