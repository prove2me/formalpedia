-- Prove2me | solution 1 for SphereOddDegree.degreePos_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:36:40.594319+00:00
-- url     : https://prove2.me/submissions/c73f2731-286b-49ce-b082-96b0e8d9c009

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_55.hex_dd.Thm_SphereOddDegree_degreeOfIso_const


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (c : Sphere n) :
    degreePos o hn (ContinuousMap.const (Sphere n) c) = 0 :=
  degreeOfIso_const (o.iso n hn) (by omega) c
end SphereOddDegree
