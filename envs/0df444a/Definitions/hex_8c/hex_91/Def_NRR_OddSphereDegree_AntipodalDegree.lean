-- Prove2me | Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
-- name    : NRR_OddSphereDegree_AntipodalDegree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:21:31.456144+00:00
-- url     : https://prove2.me/theorems/8c916410-147f-5629-a5b0-dee15f757eb6
-- title:
--   Antipodal Degree
-- statement:
--   Definitions and structural lemmas for Antipodal Degree, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory
namespace SphereOddDegree
abbrev ambientNeg (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  -LinearMap.id
def DegreeEqAmbientDet {n : ℕ} (e : SphereTopHomologyIso n) : Prop :=
  (degreeOfIso e (antipodal n) : ℝ) = LinearMap.det (ambientNeg n)
namespace SphereOrientation
variable (o : SphereOrientation)
end SphereOrientation
end SphereOddDegree


