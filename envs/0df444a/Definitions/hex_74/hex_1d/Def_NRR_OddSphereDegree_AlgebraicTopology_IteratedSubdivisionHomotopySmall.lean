-- Prove2me | Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
-- name    : NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:11:23.686029+00:00
-- url     : https://prove2.me/theorems/741db91c-0101-5d09-bc16-66b157a39b70
-- title:
--   Iterated Subdivision Homotopy Small
-- statement:
--   Definitions and structural lemmas for Iterated Subdivision Homotopy Small, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean

import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Mathlib
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
variable {X : TopCat.{0}}
end AffineBarycentricSubdivision
end SphereOddDegree


