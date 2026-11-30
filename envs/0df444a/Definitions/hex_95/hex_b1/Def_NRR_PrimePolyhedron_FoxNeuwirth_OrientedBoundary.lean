-- Prove2me | Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:09:57.501869+00:00
-- url     : https://prove2.me/theorems/95b12487-4cd0-59aa-986c-fcd629f9a6cd
-- title:
--   Oriented Boundary
-- statement:
--   Definitions and structural lemmas for Oriented Boundary, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
namespace NRR
variable {p : Nat}
namespace FoxNeuwirth
noncomputable section
def faces (b : BarredPermutation p) : Finset (BarredPermutation p) :=
  Finset.univ.filter fun a => a.IsFace b
def facets (b : BarredPermutation p) : Finset (BarredPermutation p) :=
  Finset.univ.filter fun a => a.IsFacet b
def unsignedIncidence (a b : BarredPermutation p) : Int :=
  if a.IsFacet b then 1 else 0
def signedIncidence (a b : BarredPermutation p) : Int :=
  if a.IsFacet b then a.orientationSign * b.orientationSign else 0
def boundarySupport (b : BarredPermutation p) : Finset (BarredPermutation p) :=
  Finset.univ.filter fun a => signedIncidence a b ≠ 0
def cellularBoundary (b : BarredPermutation p) : BarredPermutation p → Int :=
  fun a => signedIncidence a b
end
end FoxNeuwirth
end NRR


