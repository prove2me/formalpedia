-- Prove2me | Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
-- name    : NRR_OddSphereDegree_DegreeAPIStrengthening
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:09:00.393173+00:00
-- url     : https://prove2.me/theorems/8a60b5ab-561e-52e9-9c47-1f48122bcff8
-- title:
--   Degree APIStrengthening
-- statement:
--   Definitions and structural lemmas for Degree APIStrengthening, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
namespace SphereOddDegree
def degreeOfIsoTop {n : ℕ} (e : SphereTopHomologyIso n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) : ℤ :=
  degreeRingHomOfIso _ e ((singularHomologyℤ n).map g)
namespace SphereOrientation
variable (o : SphereOrientation)
end SphereOrientation
end SphereOddDegree


