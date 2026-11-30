-- Prove2me | Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:11:33.921955+00:00
-- url     : https://prove2.me/theorems/5833bcbb-2a9c-4cc4-9c74-e4446f0e2200
-- title:
--   Barycentric Subdivision Diameter
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Diameter, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean

import Mathlib
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
namespace SphereOddDegree
namespace BarycentricSubdivisionDiameter
noncomputable def contractionFactor (n : ℕ) : ℝ := (n : ℝ) / (n + 1)
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def stepVertices (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) → E :=
  fun k => ((k.val + 1 : ℝ))⁻¹ • ∑ j ∈ Finset.Iic k, V (π j)
noncomputable def iterVertices (n : ℕ) : (N : ℕ) → (Fin N → Equiv.Perm (Fin (n + 1))) →
    (Fin (n + 1) → E) → (Fin (n + 1) → E)
  | 0, _, V => V
  | N + 1, πs, V =>
      stepVertices n (iterVertices n N (fun i => πs i.castSucc) V) (πs (Fin.last N))
end Normed
noncomputable def stdVerts (n : ℕ) : Fin (n + 1) → (Fin (n + 1) → ℝ) :=
  fun k => Pi.single k 1
end BarycentricSubdivisionDiameter
end SphereOddDegree


