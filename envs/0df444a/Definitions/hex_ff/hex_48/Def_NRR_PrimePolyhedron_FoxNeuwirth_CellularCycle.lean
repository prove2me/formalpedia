-- Prove2me | Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:29:03.654512+00:00
-- url     : https://prove2.me/theorems/ff48b30e-9bc5-5221-82eb-36b193e4e397
-- title:
--   Cellular Cycle
-- statement:
--   Definitions and structural lemmas for Cellular Cycle, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Theorems.hex_86.hex_8b.Thm_NRR_FoxNeuwirth_referenceSignedOrbitCount_ne_zero

set_option autoImplicit true
namespace NRR
variable {p : Nat}
namespace FoxNeuwirth
structure CellularTopCycle (hp : Nat.Prime p) where
  coefficient : BarredPermutation.TopCell p → ZMod p
  boundaryCoefficient : BarredPermutation p → ProperSplit p → ZMod p
  coefficient_eq : ∀ c, coefficient c = orientedTopCoefficient (c : BarredPermutation p)
  boundaryCoefficient_eq :
    ∀ a s, boundaryCoefficient a s = orientedOrbitBoundaryCoefficient a s
  boundary_zero : ∀ a s, boundaryCoefficient a s = 0
abbrev CellularTopCycle.TopCell (_ : CellularTopCycle hp) : Type :=
  BarredPermutation.TopCell p
abbrev CellularTopCycle.FacetOrbit (_ : CellularTopCycle hp) : Type :=
  ProperSplit p
noncomputable def cellularTopCycle (hp : Nat.Prime p) : CellularTopCycle hp where
  coefficient := fun c => orientedTopCoefficient (c : BarredPermutation p)
  boundaryCoefficient := orientedOrbitBoundaryCoefficient
  coefficient_eq := by intro c; rfl
  boundaryCoefficient_eq := by intro a s; rfl
  boundary_zero := orientedOrbitBoundaryCoefficient_eq_zero hp
structure CellularObstruction (hp : Nat.Prime p) where
  cycle : CellularTopCycle hp
  referenceCount : ZMod p
  referenceCount_eq : referenceCount = referenceSignedOrbitCount hp
  referenceCount_ne_zero : referenceCount ≠ 0
noncomputable def cellularObstruction (hp : Nat.Prime p) : CellularObstruction hp where
  cycle := cellularTopCycle hp
  referenceCount := referenceSignedOrbitCount hp
  referenceCount_eq := rfl
  referenceCount_ne_zero := referenceSignedOrbitCount_ne_zero hp
end FoxNeuwirth
end NRR


