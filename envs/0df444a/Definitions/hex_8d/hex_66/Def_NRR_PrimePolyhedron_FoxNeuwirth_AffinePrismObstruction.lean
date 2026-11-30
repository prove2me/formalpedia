-- Prove2me | Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:03:18.291163+00:00
-- url     : https://prove2.me/theorems/8d66333f-5fad-5bd9-992b-7d16b1b494ea
-- title:
--   Affine Prism Obstruction
-- statement:
--   Definitions and structural lemmas for Affine Prism Obstruction, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePrismObstruction.lean

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
set_option autoImplicit true
namespace NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
namespace StandardSimplex
end StandardSimplex
namespace FoxNeuwirthOrderComplex
structure CoordinateAffineVertexMap (p : Nat) where
  vertexValue : BarredPermutation p → Fin p → Real
namespace CoordinateAffineVertexMap
noncomputable def value
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1)) : Fin p → Real :=
  fun i => ∑ j : Fin (p - 1 + 1), w j * F.vertexValue (s j) i
noncomputable def globalValue
    (F : CoordinateAffineVertexMap p)
    (x : Realization p) : Fin p → Real :=
  fun i => ∑ c : BarredPermutation p, x c * F.vertexValue c i
noncomputable def deviation
    (hp : Nat.Prime p) (F : CoordinateAffineVertexMap p) :
    AffineVertexMap p (p - 1) where
  vertexValue c r :=
    F.vertexValue c (ReferenceAffineOrbitCount.coordinateLabel hp r) -
      F.vertexValue c (ReferenceAffineOrbitCount.lastLabel hp)
noncomputable def mean
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1)) : Real :=
  coordinateMean hp.pos (F.value s w)
def HasPositiveInteriorZero
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1)) : Prop :=
  ∃ w : StandardSimplex (p - 1),
    StandardSimplex.IsInterior w ∧
      (∀ r, (F.deviation hp).value s w r = 0) ∧
      0 < F.mean hp s w
noncomputable instance hasPositiveInteriorZeroDecidable
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1)) :
    Decidable (F.HasPositiveInteriorZero hp s) :=
  Classical.propDecidable _
noncomputable def positiveLocalZeroIndex
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1)) : ZMod p :=
  if F.HasPositiveInteriorZero hp s then
    AffineVertexMap.determinantIndex ((F.deviation hp).determinant s)
  else 0
end CoordinateAffineVertexMap
namespace AffinePrismObstruction
open CoordinateAffineVertexMap
noncomputable def positiveIndex
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p) :
    PrimeOrbitCycle.TopOrbit hp → ZMod p :=
  fun q => F.positiveLocalZeroIndex hp (ReferenceAffineOrbitCount.topRepr hp q)
structure Transgression
    (hp : Nat.Prime p)
    (F₀ F₁ : CoordinateAffineVertexMap p) where
  facetIndex : PrimeOrbitCycle.FacetOrbit hp → ZMod p
  index_difference :
    positiveIndex hp F₁ - positiveIndex hp F₀ =
      (PrimeOrbitCycle.orbitCycle hp).coboundary facetIndex
namespace Transgression
end Transgression
structure LocalPrismFamily
    {X : Type*} [TopologicalSpace X]
    (hp : Nat.Prime p) (carrier : Set X) where
  map : ∀ z : X, z ∈ carrierᶜ → CoordinateAffineVertexMap p
  local_prism :
    ∀ (z : X) (hz : z ∈ carrierᶜ),
      ∃ (U : Set X) (hUout : U ⊆ carrierᶜ),
        IsOpen U ∧ z ∈ U ∧
          ∀ (w : X) (hw : w ∈ U),
            Nonempty (Transgression hp (map z hz) (map w (hUout hw)))
namespace LocalPrismFamily
noncomputable def value
    {X : Type*} [TopologicalSpace X]
    {hp : Nat.Prime p} {carrier : Set X}
    (D : LocalPrismFamily hp carrier)
    (z : X) (hz : z ∈ carrierᶜ) : ZMod p :=
  (PrimeOrbitCycle.orbitCycle hp).zeroCount (positiveIndex hp (D.map z hz))
end LocalPrismFamily
end AffinePrismObstruction
noncomputable def childCoordinateVertexMap
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval) : CoordinateAffineVertexMap p where
  vertexValue c i :=
    (orderComplexModel hp).childTestMap hA phi
      (((z.1, Realization.vertex c), z.2)) i
end FoxNeuwirthOrderComplex
end NRR


