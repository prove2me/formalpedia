-- Prove2me | solution 2 for P2M_SphereOddDegree_singularHomology__punit_isZero_829b4b08f335
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:04:26.271992+00:00
-- url     : https://prove2.me/submissions/461ab17e-f3b0-45cb-bb46-78e9b8416ab4

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Tactic


set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) :
    IsZero ((singularHomologyℤ n).obj (TopCat.of PUnit.{1}))  := by
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n _ _ hn



