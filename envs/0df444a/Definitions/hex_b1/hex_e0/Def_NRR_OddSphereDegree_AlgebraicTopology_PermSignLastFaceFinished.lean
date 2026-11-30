-- Prove2me | Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
-- name    : NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:37:25.78331+00:00
-- url     : https://prove2.me/theorems/b1e0be2b-b83b-4be9-b82e-9c85e65ce721
-- title:
--   Perm Sign Last Face Finished
-- statement:
--   Definitions and structural lemmas for Perm Sign Last Face Finished, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
def lastVertex (n : ℕ) : Fin (n + 2) :=
  ⟨n + 1, by omega⟩
noncomputable def extendLastPerm {n : ℕ}
    (ρ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) :=
  ρ.viaFintypeEmbedding (Fin.castSuccOrderEmb.toEmbedding)
noncomputable def insertLastPerm {n : ℕ} (j : Fin (n + 2)) :
    Equiv.Perm (Fin (n + 2)) :=
  (finRotate (n + 2)).trans j.cycleRange.symm
end AffineBarycentricSubdivision
end SphereOddDegree


