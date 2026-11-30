-- Prove2me | Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:58:28.103199+00:00
-- url     : https://prove2.me/theorems/90aab45d-0371-567e-ad72-218a41ac0aa0
-- title:
--   Singular Cohomology Homotopy Invariance
-- statement:
--   Definitions and structural lemmas for Singular Cohomology Homotopy Invariance, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
namespace SphereOddDegree
universe u v w
def SingularCohomologyPrism (R : Type) [CommRing R] (M : ModuleCat.{0} R) : Prop :=
  ∀ {X Y : TopCat.{0}} {f g : X ⟶ Y},
    ContinuousMap.Homotopy f.hom g.hom →
      Nonempty (Homotopy (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map f)
                         (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map g))
end SphereOddDegree


