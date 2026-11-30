-- Prove2me | solution 1 for SphereOddDegree.not_homotopic_of_degreePos_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:11:49.294498+00:00
-- url     : https://prove2.me/submissions/1e00ff05-1dce-437b-877a-628d8afb1236

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_d9.hex_24.Thm_SphereOddDegree_degreePos_homotopy

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) {f g : C(Sphere n, Sphere n)}
    (h : degreePos o hn f ≠ degreePos o hn g) :
    ¬ ContinuousMap.Homotopic f g :=
  fun hh => h (degreePos_homotopy o hn hh)
end SphereOddDegree
