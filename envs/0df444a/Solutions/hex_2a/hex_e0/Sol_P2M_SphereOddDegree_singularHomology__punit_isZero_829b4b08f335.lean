-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__punit_isZero_829b4b08f335
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:42.249133+00:00
-- url     : https://prove2.me/submissions/41639940-5fd7-4e6f-a83b-74442e44f360

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) :
    IsZero ((singularHomologyℤ n).obj (TopCat.of PUnit.{1})) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1}) hn
end SphereOddDegree
