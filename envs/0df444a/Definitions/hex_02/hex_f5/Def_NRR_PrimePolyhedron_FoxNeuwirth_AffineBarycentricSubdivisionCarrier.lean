-- Prove2me | Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:12:50.036696+00:00
-- url     : https://prove2.me/theorems/02f5bc97-fbd0-53b5-8d7a-c0fbde0be85a
-- title:
--   Affine Barycentric Subdivision Carrier
-- statement:
--   Definitions and structural lemmas for Affine Barycentric Subdivision Carrier, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
end AffineBarycentricSubdivision
end SphereOddDegree
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
def prefixSet
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (r : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.Iic r).image pi
end AffineBarycentricSubdivision
end SphereOddDegree
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
end AffineBarycentricSubdivision
end SphereOddDegree
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
end AffineBarycentricSubdivision
end SphereOddDegree


