-- Prove2me | Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
-- name    : NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:14:42.518859+00:00
-- url     : https://prove2.me/theorems/cc3f9dda-1128-580c-bfc4-22467b898416
-- title:
--   Degree Functoriality And Homotopy
-- statement:
--   Definitions and structural lemmas for Degree Functoriality And Homotopy, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeFunctorialityAndHomotopy.lean

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
def degreeMonoidHomTop {n : ℕ} (e : SphereTopHomologyIso n) :
    End (TopCat.sphere.{0} n) →* ℤ :=
  (degreeRingHomOfIso _ e).toMonoidHom.comp
    ((singularHomologyℤ n).mapEnd (TopCat.sphere.{0} n))
namespace SphereOrientation
variable (o : SphereOrientation)
def degreeTop {n : ℕ} (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) : ℤ :=
  degreeOfIsoTop (o.iso n) g
end SphereOrientation
end SphereOddDegree


