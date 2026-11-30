-- Prove2me | Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
-- name    : NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:54:32.536919+00:00
-- url     : https://prove2.me/theorems/fe3a9bba-b573-5199-955a-dc7dcac59ca9
-- title:
--   Homotopy Invariance
-- statement:
--   Definitions and structural lemmas for Homotopy Invariance, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
def SingularPrismOperator : Prop :=
  ∀ {X Y : TopCat.{0}} {f g : X ⟶ Y},
    ContinuousMap.Homotopy f.hom g.hom →
      Nonempty (Homotopy (singularChainℤ.map f) (singularChainℤ.map g))
end SphereOddDegree


