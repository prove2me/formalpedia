-- Prove2me | solution 2 for SphereOddDegree.setInclusionTopCat_comp_sInclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:15.395584+00:00
-- url     : https://prove2.me/submissions/dc4b7322-349d-49b1-ab89-11a02c581fad

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
theorem solution (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    setInclusionTopCat X S T h ≫ sInclusion T = sInclusion S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
