-- Prove2me | Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:41:42.041044+00:00
-- url     : https://prove2.me/theorems/143c014f-61fb-530a-a7ef-a240a40fdc6f
-- title:
--   Route BCanonical Coordinate Split
-- statement:
--   Definitions and structural lemmas for Route BCanonical Coordinate Split, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBCanonicalCoordinateSplit.lean

import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Set
import Theorems.hex_13.hex_9e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_MixedFaceCase_vectorParameter_injective

set_option autoImplicit true
namespace NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open Parameters
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace MixedFaceCase
def IsSelectedVectorParameter
    (κ : MixedFaceCase hp C) (q : MovableParameter hp C) : Prop :=
  q ∈ Set.range (κ.vectorParameter hp C)
noncomputable instance isSelectedVectorParameterDecidable
    (κ : MixedFaceCase hp C) :
    DecidablePred (κ.IsSelectedVectorParameter hp C) :=
  Classical.decPred _
abbrev SelectedVectorParameter (κ : MixedFaceCase hp C) :=
  {q : MovableParameter hp C // κ.IsSelectedVectorParameter hp C q}
abbrev RemainingMovableParameter (κ : MixedFaceCase hp C) :=
  {q : MovableParameter hp C // ¬ κ.IsSelectedVectorParameter hp C q}
noncomputable def vectorParameterEquiv
    (κ : MixedFaceCase hp C) :
    Fin p ≃ κ.SelectedVectorParameter hp C :=
  Equiv.ofInjective (κ.vectorParameter hp C) (κ.vectorParameter_injective hp C)
noncomputable def parameterSplit
    (κ : MixedFaceCase hp C) :
    MovableParameterSpace hp C ≃ᵐ
      ((κ.SelectedVectorParameter hp C → Real) ×
       (κ.RemainingMovableParameter hp C → Real)) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : MovableParameter hp C => Real)
    (κ.IsSelectedVectorParameter hp C)
end MixedFaceCase
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


