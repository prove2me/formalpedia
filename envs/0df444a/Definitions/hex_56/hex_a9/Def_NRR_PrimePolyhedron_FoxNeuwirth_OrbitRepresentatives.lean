-- Prove2me | Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:30:08.663251+00:00
-- url     : https://prove2.me/theorems/56a9d94a-f953-5ee4-8030-f1a653764727
-- title:
--   Orbit Representatives
-- statement:
--   Definitions and structural lemmas for Orbit Representatives, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitRepresentatives.lean

import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
set_option autoImplicit true
namespace NRR
open scoped BigOperators
structure OrbitRepresentativeData (G X : Type*)
    [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [DecidableEq X] where
  representatives : Finset X
  covers : ∀ x : X, ∃ r ∈ representatives, ∃ g : G, g • r = x
  uniqueOrbit : ∀ r₁ ∈ representatives, ∀ r₂ ∈ representatives,
    (∃ g : G, g • r₁ = r₂) → r₁ = r₂
namespace OrbitRepresentativeData
variable {G X R : Type*}
  [Group G] [MulAction G X] [Fintype G] [Fintype X]
  [DecidableEq X] [CommRing R]
def orbitSum (D : OrbitRepresentativeData G X) (f : X → R) : R :=
  ∑ x ∈ D.representatives, f x
end OrbitRepresentativeData
namespace FoxNeuwirth
variable {p : Nat}
noncomputable instance instFintypePrimeSymmetry (hp : Nat.Prime p) :
    Fintype (PrimeSymmetry hp) :=
  Fintype.ofFinite _
abbrev CellularTopOrbitRepresentatives (hp : Nat.Prime p) :=
  OrbitRepresentativeData (PrimeSymmetry hp) (BarredPermutation.TopCell p)
end FoxNeuwirth
end NRR


