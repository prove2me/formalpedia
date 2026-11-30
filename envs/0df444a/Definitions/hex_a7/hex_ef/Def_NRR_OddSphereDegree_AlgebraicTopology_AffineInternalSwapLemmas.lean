-- Prove2me | Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
-- name    : NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:30:17.512287+00:00
-- url     : https://prove2.me/theorems/a7efc0af-0810-4c74-81f4-a98b33e14b97
-- title:
--   Affine Internal Swap Lemmas
-- statement:
--   Definitions and structural lemmas for Affine Internal Swap Lemmas, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
section BarycenterReindex
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
end BarycenterReindex
noncomputable def prefixDomainAdjacentSwap {n : ℕ} (i : Fin (n + 1))
    (k : Fin (n + 2)) (hik : i.val + 1 ≤ k.val) :
    Equiv.Perm (Fin (k.val + 1)) :=
  Equiv.swap
    ⟨i.val, by omega⟩
    ⟨i.val + 1, by omega⟩
end AffineBarycentricSubdivision
end SphereOddDegree


