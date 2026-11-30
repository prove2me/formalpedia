-- Prove2me | Definitions.hex_90.hex_65.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBInstantiation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBInstantiation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T14:25:13.933593+00:00
-- url     : https://prove2.me/theorems/9065eaa3-9e1b-50bc-b62c-a71084adbc41
-- title:
--   Stable Full Collar Route BInstantiation
-- statement:
--   Definitions and structural lemmas for Stable Full Collar Route BInstantiation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBInstantiation.lean

import Definitions.hex_78.hex_2b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
import Theorems.hex_bd.hex_62.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBComplete_exists_smallGenericPerturbation_affinePullback_unconditional

set_option autoImplicit true
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace StableFullCollarRouteBInstantiation
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericPerturbation
open StableFullCollarOriginMargin
open StableFullCollarRouteB
open StableFullCollarRouteBComplete
variable {p : Nat}
noncomputable def routeBPerturbation
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (eps : Real) (heps : 0 < eps) :
    SmallGenericPerturbationResult hp
      (baseData hp F0 F1 H A0 A1).collar.cells
      (baseData hp F0 F1 H A0 A1).assignment eps
      (baseData hp F0 F1 H A0 A1).margin :=
  Classical.choice
    (exists_smallGenericPerturbation_affinePullback_unconditional
      hp F0 F1 H A0 A1 heps)
noncomputable def perturbedAssignment
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (eps : Real) (heps : 0 < eps) :
    Assignment hp (baseData hp F0 F1 H A0 A1).collar.cells :=
  assignmentOfMovableParameters hp
    (baseData hp F0 F1 H A0 A1).collar.cells
    (baseData hp F0 F1 H A0 A1).assignment
    (routeBPerturbation hp F0 F1 H A0 A1 eps heps).move
end StableFullCollarRouteBInstantiation
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


