-- Prove2me | Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:10:24.249649+00:00
-- url     : https://prove2.me/theorems/55aa4095-c01a-5a97-a326-aa481d0eb889
-- title:
--   Refined Chart Carrier Equivariant
-- statement:
--   Definitions and structural lemmas for Refined Chart Carrier Equivariant, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean

import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace RefinedChartCarrierEquivariant
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open RefinedChartCarrierCore
variable {p : Nat}
def maximalCoordinateIndex (i : Fin p) : Fin (p - 1 + 1) :=
  Fin.cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by
    intro h
    subst p
    exact Fin.elim0 i))).symm i
noncomputable def simplexValue
    (s : Simplex p (p - 1)) (N : Nat) (rho : RefinementWord p N)
    (F : ContinuousCoordinateMap p) (w : StandardSimplex (p - 1)) : Fin p → Real :=
  fun c => ∑ i : Fin p,
    w (maximalCoordinateIndex i) *
      F (s.refinedVertex N rho i) c
end RefinedChartCarrierEquivariant
end FoxNeuwirthOrderComplex
end NRR


