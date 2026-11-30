-- Prove2me | Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:34:55.013336+00:00
-- url     : https://prove2.me/theorems/2a7a944b-b6f1-5fdd-bbb7-d0dbd501523a
-- title:
--   Stable Full Collar Origin Margin
-- statement:
--   Definitions and structural lemmas for Stable Full Collar Origin Margin, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMargin.lean

import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Theorems.hex_09.hex_0f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_exists_positive_localAffineCoordinateNormMargin
import Theorems.hex_fd.hex_bf.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivision_ExplicitRelativeStableCollarCertificate_horizontalVertexFixed

set_option autoImplicit true
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace StableFullCollarOriginMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open StablePatchedHomotopyFineMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
structure FineFullCollarData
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
  baseAvoidsOrigin : ∀ q : collar.cells.Cell,
    AvoidsOrigin (localVertexMap hp collar.cells assignment q)
def FineFullCollarConstructionTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map),
      Nonempty (FineFullCollarData hp H A₀ A₁)
structure FullCollarOriginMarginData
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    extends FineFullCollarData hp H A₀ A₁ where
  margin : Real
  margin_pos : 0 < margin
  coordinateNormMargin :
    LocalAffineCoordinateNormMargin hp collar.cells assignment margin
namespace FullCollarOriginMarginData
noncomputable def ofFineFullCollarData
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : FineFullCollarData hp H A₀ A₁) :
    FullCollarOriginMarginData hp H A₀ A₁ :=
  let hmargin := exists_positive_localAffineCoordinateNormMargin hp D.collar.cells
    D.assignment D.baseAvoidsOrigin
  { toFineFullCollarData := D
    margin := Classical.choose hmargin
    margin_pos := (Classical.choose_spec hmargin).1
    coordinateNormMargin := (Classical.choose_spec hmargin).2 }
end FullCollarOriginMarginData
end StableFullCollarOriginMargin
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


