-- Prove2me | solution 1 for P2M_SphereOddDegree_kroneckerMap_homology__1655882530bb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:30:58.404648+00:00
-- url     : https://prove2.me/submissions/8f067243-b7ee-4d1e-add6-86889f119628

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    (cochainCxZMod2 X).homologyπ n ≫ kroneckerMap X n = kroneckerCyclesMap X n :=
  ((cochainCxZMod2 X).homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl).fac
    (CokernelCofork.ofπ (kroneckerCyclesMap X n) (kroneckerCyclesMap_toCycles X n))
    WalkingParallelPair.one
end SphereOddDegree
