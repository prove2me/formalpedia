-- Prove2me | Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:28:17.647071+00:00
-- url     : https://prove2.me/theorems/22b2ebb8-6133-5a19-9d95-48de8be55e17
-- title:
--   Stable Collar Relative Subdivision Exact
-- statement:
--   Definitions and structural lemmas for Stable Collar Relative Subdivision Exact, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Theorems.hex_17.hex_26.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_FoxNeuwirthRelativeAffineCollar_localPositiveRayStokes_of_positiveRayGeneralPosition
import Theorems.hex_fd.hex_bf.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivision_ExplicitRelativeStableCollarCertificate_horizontalVertexFixed

set_option autoImplicit true
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace StableCollarRelativeSubdivisionExact
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
structure ZeroFreeEndpointInterpolant
    (hp : Nat.Prime p) (F : ZeroFreeMap hp) where
  map : ZeroFreeMap hp
  zeroFreeStraightLine : ∀ x (t : Set.Icc (0 : Real) 1),
    (1 - t.1) • F.map x + t.1 • map.map x ≠ 0
noncomputable def patchedHomotopy
    {hp : Nat.Prime p} {F₀ F₁ : ZeroFreeMap hp}
    (I₀ : ZeroFreeEndpointInterpolant hp F₀)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (I₁ : ZeroFreeEndpointInterpolant hp F₁) :
    ZeroFreeHomotopy hp I₀.map I₁.map :=
  (ZeroFreeHomotopy.segment F₀ I₀.map I₀.zeroFreeStraightLine).symm.trans
    (H.trans (ZeroFreeHomotopy.segment F₁ I₁.map I₁.zeroFreeStraightLine))
structure ExactRelativeStableCollarData
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) where
  commonLevel : Nat
  timeLevel : Nat
  collar : EndpointIdentifiedRelativeAffineCollar hp
    A₀.toRegularApproximation.level A₁.toRegularApproximation.level
    commonLevel timeLevel
  assignment : Assignment hp collar.cells
  horizontalVertexFixed : HorizontalVertexFixed hp A₀ A₁ collar assignment
  localPositiveRayStokes :
    collar.toFoxNeuwirthRelativeAffineCollar.LocalPositiveRayStokes hp assignment
namespace ExactRelativeStableCollarData
noncomputable def ofExplicitRelativeStableCollarCertificate
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (C : StableCollarRelativeSubdivision.ExplicitRelativeStableCollarCertificate hp H A₀ A₁) :
    ExactRelativeStableCollarData hp H A₀ A₁ where
  commonLevel := C.commonLevel
  timeLevel := C.timeLevel
  collar := C.collar
  assignment := C.assignment
  horizontalVertexFixed := C.horizontalVertexFixed
  localPositiveRayStokes := C.localPositiveRayStokes
end ExactRelativeStableCollarData
structure ExactRelativeStableCollarGeneralPositionData
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) where
  commonLevel : Nat
  timeLevel : Nat
  collar : EndpointIdentifiedRelativeAffineCollar hp
    A₀.toRegularApproximation.level A₁.toRegularApproximation.level
    commonLevel timeLevel
  assignment : Assignment hp collar.cells
  horizontalVertexFixed : HorizontalVertexFixed hp A₀ A₁ collar assignment
  positiveRayGeneralPosition : ∀ q : collar.cells.Cell,
    PositiveRayGeneralPosition hp (localVertexMap hp collar.cells assignment q)
namespace ExactRelativeStableCollarGeneralPositionData
noncomputable def toExactRelativeStableCollarData
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : ExactRelativeStableCollarGeneralPositionData hp H A₀ A₁) :
    ExactRelativeStableCollarData hp H A₀ A₁ where
  commonLevel := D.commonLevel
  timeLevel := D.timeLevel
  collar := D.collar
  assignment := D.assignment
  horizontalVertexFixed := D.horizontalVertexFixed
  localPositiveRayStokes :=
    FoxNeuwirthRelativeAffineCollar.localPositiveRayStokes_of_positiveRayGeneralPosition
      hp D.collar.toFoxNeuwirthRelativeAffineCollar D.assignment
        D.positiveRayGeneralPosition
end ExactRelativeStableCollarGeneralPositionData
def ExactRelativeStableCollarConstructionTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map),
      Nonempty (ExactRelativeStableCollarData hp H A₀ A₁)
end StableCollarRelativeSubdivisionExact
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


