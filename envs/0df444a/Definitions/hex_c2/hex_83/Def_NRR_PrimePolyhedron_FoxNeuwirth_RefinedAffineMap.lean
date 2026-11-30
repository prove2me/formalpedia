-- Prove2me | Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:08:38.52735+00:00
-- url     : https://prove2.me/theorems/c28386cd-6ea5-5717-a7d5-a73f77defcd2
-- title:
--   Refined Affine Map
-- statement:
--   Definitions and structural lemmas for Refined Affine Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedAffineMap.lean

import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Theorems.hex_36.hex_66.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_continuous_globalValue

set_option autoImplicit true
namespace NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace FoxNeuwirthOrderComplex
namespace RefinedAffineMap
variable {p : Nat}
abbrev TopCell (hp : Nat.Prime p) (N : Nat) :=
  PrimeOrbitCycle.TopOrbit hp × RefinementWord p N
noncomputable instance (hp : Nat.Prime p) (N : Nat) : Fintype (TopCell hp N) := inferInstance
noncomputable instance (hp : Nat.Prime p) (N : Nat) : DecidableEq (TopCell hp N) := inferInstance
noncomputable def subdivisionSign (N : Nat) (rho : RefinementWord p N) : ZMod p :=
  ∏ r : Fin N, ((Equiv.Perm.sign (rho r) : ℤ) : ZMod p)
noncomputable def subdivisionSignInt (N : Nat) (rho : RefinementWord p N) : Int :=
  ∏ r : Fin N, (Equiv.Perm.sign (rho r) : Int)
abbrev ContinuousCoordinateMap (p : Nat) := C(Realization p, Fin p → Real)
noncomputable def chart
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N) :
    C(Delta (p - 1), Realization p) :=
  (ReferenceAffineOrbitCount.topRepr hp q.1).refinedContinuousMap N q.2
noncomputable def vertex
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N) (i : Fin (p - 1 + 1)) : Realization p :=
  chart hp N q (stdSimplex.vertex (S := Real) i)
noncomputable def vertexValue
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N)
    (i : Fin (p - 1 + 1)) (j : Fin p) : Real :=
  F (vertex hp N q i) j
noncomputable def value
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N)
    (w : StandardSimplex (p - 1)) : Fin p → Real :=
  fun j => ∑ i : Fin (p - 1 + 1), w i * vertexValue hp N F q i j
noncomputable def deviationVertexValue
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N)
    (i : Fin (p - 1 + 1)) (r : Fin (p - 1)) : Real :=
  vertexValue hp N F q i (ReferenceAffineOrbitCount.coordinateLabel hp r) -
    vertexValue hp N F q i (ReferenceAffineOrbitCount.lastLabel hp)
noncomputable def augmentedMatrix
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N) :
    Matrix (Fin (p - 1 + 1)) (Fin (p - 1 + 1)) Real :=
  fun r i => Fin.lastCases (1 : Real)
    (fun k => deviationVertexValue hp N F q i k) r
noncomputable def determinant
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N) : Real :=
  Matrix.det (augmentedMatrix hp N F q)
def HasPositiveInteriorZero
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N) : Prop :=
  ∃ w : StandardSimplex (p - 1),
    StandardSimplex.IsInterior w ∧
      (∀ r : Fin (p - 1),
        value hp N F q w (ReferenceAffineOrbitCount.coordinateLabel hp r) =
          value hp N F q w (ReferenceAffineOrbitCount.lastLabel hp)) ∧
      0 < coordinateMean hp.pos (value hp N F q w)
noncomputable instance hasPositiveInteriorZeroDecidable
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N) :
    Decidable (HasPositiveInteriorZero hp N F q) :=
  Classical.propDecidable _
noncomputable def localIndex
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p) (q : TopCell hp N) : ZMod p :=
  if HasPositiveInteriorZero hp N F q then
    AffineVertexMap.determinantIndex (determinant hp N F q)
  else 0
noncomputable def coefficient
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N) : ZMod p :=
  (PrimeOrbitCycle.orbitCycle hp).coefficient q.1 * subdivisionSign N q.2
noncomputable def zeroCount
    (hp : Nat.Prime p) (N : Nat) (F : ContinuousCoordinateMap p) : ZMod p :=
  ∑ q : TopCell hp N, coefficient hp N q * localIndex hp N F q
noncomputable def segment
    (F G : ContinuousCoordinateMap p) (t : Real) : ContinuousCoordinateMap p where
  toFun x := (1 - t) • F x + t • G x
  continuous_toFun :=
    (F.continuous.const_smul (1 - t)).add (G.continuous.const_smul t)
noncomputable def ofCoordinateAffineVertexMap
    (F : CoordinateAffineVertexMap p) : ContinuousCoordinateMap p where
  toFun := F.globalValue
  continuous_toFun := F.continuous_globalValue
end RefinedAffineMap
end FoxNeuwirthOrderComplex
end NRR
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap


