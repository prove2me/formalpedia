-- Prove2me | solution 3 for SphereOddDegree.singularCohomologyFunctor_map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:34.512574+00:00
-- url     : https://prove2.me/submissions/329308a9-ea1e-48ea-a80b-de87fca359a2

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) (X : TopCat.{0}ᵒᵖ) :
    (singularCohomologyFunctor R M n).map (𝟙 X) = 𝟙 _ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold singularCohomologyFunctor; try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
