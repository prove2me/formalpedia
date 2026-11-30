-- Prove2me | Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:16:24.288467+00:00
-- url     : https://prove2.me/theorems/52eae70b-a8fb-5599-846a-e7790269cb0c
-- title:
--   Equivariant Prism Subdivision Margin
-- statement:
--   Definitions and structural lemmas for Equivariant Prism Subdivision Margin, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean

import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp

set_option autoImplicit true
namespace NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismSubdivisionMargin
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open SubdivisionPrismCharts
variable {p : Nat}
noncomputable def basePrismChart
    (hp : Nat.Prime p) (N : Nat) (q : BasePrismCell hp N) :
    C(Delta p, Realization p × Set.Icc (0 : Real) 1) where
  toFun w :=
    let u : StandardSimplex p := StandardSimplex.ofDelta w
    let st := staircasePoint hp q.2 u
    (RefinedAffineMap.chart hp N q.1 (StandardSimplex.toDelta st.1), st.2)
  continuous_toFun := by
    have hspatial : Continuous fun w : Delta p =>
        StandardSimplex.toDelta
          (spatialPoint hp q.2 (StandardSimplex.ofDelta w)) := by
      apply Continuous.subtype_mk
      change Continuous fun w : Delta p => fun i =>
        ∑ j : Fin (p + 1),
          if Fin.cast (Nat.sub_add_cancel hp.pos).symm (staircaseSpatial hp q.2 j) = i then
            StandardSimplex.ofDelta w j else 0
      apply continuous_pi
      intro i
      apply continuous_finsetSum
      intro j hj
      split_ifs
      · exact (continuous_apply j).comp continuous_subtype_val
      · fun_prop
    have hinterval : Continuous fun w : Delta p =>
        intervalPoint q.2 (StandardSimplex.ofDelta w) := by
      apply Continuous.subtype_mk
      change Continuous fun w : Delta p =>
        ∑ j : Fin (p + 1), if staircaseTime q.2 j = 1 then
          StandardSimplex.ofDelta w j else 0
      apply continuous_finsetSum
      intro j hj
      split_ifs
      · exact (continuous_apply j).comp continuous_subtype_val
      · fun_prop
    exact ((RefinedAffineMap.chart hp N q.1).continuous.comp hspatial).prodMk hinterval
end EquivariantPrismSubdivisionMargin
end FoxNeuwirthOrderComplex
end NRR


