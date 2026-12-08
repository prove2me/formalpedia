-- Prove2me | solution 3 for SphereOddDegree.setInclusionTopCat_comp_sInclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:10.790889+00:00
-- url     : https://prove2.me/submissions/91f74b5d-6f0c-487a-ba11-6aebf7268e53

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold setInclusionTopCat; try unfold sInclusion; first | rfl | ring | abel | norm_num | simp_all | grind)
