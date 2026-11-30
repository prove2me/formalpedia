-- Prove2me | Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
-- name    : NRR_OddSphereDegree_DegreePositiveIntegration
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T13:08:57.042317+00:00
-- url     : https://prove2.me/theorems/b38ddc61-b18c-5ca5-a51f-eda842f8c6fe
-- title:
--   Degree Positive Integration
-- statement:
--   Definitions and structural lemmas for Degree Positive Integration, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
def degreePos (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) : ℤ :=
  degreeOfIso (o.iso n hn) f
end SphereOddDegree


