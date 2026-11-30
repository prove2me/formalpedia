-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_childMap_norm_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:04.020023+00:00
-- url     : https://prove2.me/submissions/66b45aae-3851-4c28-9101-8c5d6a821a7d

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy
import Theorems.hex_b0.hex_f7.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_exists_positive_norm_margin


set_option autoImplicit true
open NRR
open Geometry
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval)
    (hz : z ∈ ((orderComplexModel hp).projectedAllChildrenZeroSet hA phi)ᶜ) :
    ∃ m : Real, 0 < m ∧ ∀ x : Realization p, m ≤ ‖childMap hp hA phi z x‖ :=
  RefinedAffineMap.exists_positive_norm_margin
    (childMap hp hA phi z) (childMap_zeroFree hp hA phi z hz)
end NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
