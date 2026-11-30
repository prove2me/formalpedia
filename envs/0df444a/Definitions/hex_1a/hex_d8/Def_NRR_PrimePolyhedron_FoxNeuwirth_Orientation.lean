-- Prove2me | Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_Orientation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:09:16.740187+00:00
-- url     : https://prove2.me/theorems/1ad87ccf-0d04-5be7-a6b1-d94fa37ace29
-- title:
--   Orientation
-- statement:
--   Definitions and structural lemmas for Orientation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
namespace NRR
variable {p : Nat}
namespace BarredPermutation
def inversionSet (c : BarredPermutation p) : Finset (Fin p × Fin p) :=
  Finset.univ.filter fun ij =>
    ij.1.1 < ij.2.1 ∧ (c.rank ij.2).1 < (c.rank ij.1).1
def inversionCount (c : BarredPermutation p) : Nat :=
  c.inversionSet.card
def orientationSign (c : BarredPermutation p) : Int :=
  if Even c.inversionCount then 1 else -1
def orientationTransport
    (sigma : Equiv.Perm (Fin p)) (c : BarredPermutation p) : Int :=
  (c.relabel sigma).orientationSign * c.orientationSign
end BarredPermutation
end NRR


