-- Prove2me | solution 3 for SphereOddDegree.cohomologyZMod2_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:49.350472+00:00
-- url     : https://prove2.me/submissions/b45292ab-622b-4702-ae05-4ccb747f1d6f

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
theorem solution (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n = (singularCohomologyZMod2 n).obj (Opposite.op X) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cohomologyZMod2; try unfold singularCohomologyZMod2; try unfold obj; first | rfl | omega | ring | norm_num | simp_all | grind)
