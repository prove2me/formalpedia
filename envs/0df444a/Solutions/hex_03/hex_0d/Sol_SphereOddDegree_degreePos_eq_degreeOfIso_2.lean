-- Prove2me | solution 2 for SphereOddDegree.degreePos_eq_degreeOfIso
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:31.703951+00:00
-- url     : https://prove2.me/submissions/30269729-e1ab-4f9d-ae27-98a1ec414874

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) :
    degreePos o hn f = degreeOfIso (o.iso n hn) f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
