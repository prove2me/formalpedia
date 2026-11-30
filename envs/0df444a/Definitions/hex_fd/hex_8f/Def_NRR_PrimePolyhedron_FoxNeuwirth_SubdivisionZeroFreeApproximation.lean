-- Prove2me | Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:10:35.354859+00:00
-- url     : https://prove2.me/theorems/fd8fddce-df2a-5302-b086-b9640c69261e
-- title:
--   Subdivision Zero Free Approximation
-- statement:
--   Definitions and structural lemmas for Subdivision Zero Free Approximation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionZeroFreeApproximation.lean

import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace FoxNeuwirthOrderComplex
namespace RefinedAffineMap
variable {p : Nat}
structure RegularApproximation
    (hp : Nat.Prime p) (F : ContinuousCoordinateMap p) where
  /-- Common barycentric-subdivision level. -/
  level : Nat
  /-- Global continuous map whose samples define the refined PL approximation. -/
  map : ContinuousCoordinateMap p
  /-- The sampled map respects prime-symmetry relabelling. -/
  equivariant : IsEquivariantCoordinateMap hp map
  /-- Every refined top simplex is transverse to the diagonal ray. -/
  regular : ∀ q : TopCell hp level, determinant hp level map q ≠ 0
  /-- The straight-line interpolation from the original map to the sampled affine map is
  zero-free on every refined simplex. -/
  zeroFreeStraightLine :
    ∀ (q : TopCell hp level) (w : StandardSimplex (p - 1))
      (u : Set.Icc (0 : Real) 1),
      (1 - u.1) • F (chart hp level q (StandardSimplex.toDelta w)) +
        u.1 • value hp level map q w ≠ 0
namespace RegularApproximation
noncomputable def zeroCount
    {hp : Nat.Prime p} {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F) : ZMod p :=
  RefinedAffineMap.zeroCount hp A.level A.map
end RegularApproximation
end RefinedAffineMap
end FoxNeuwirthOrderComplex
end NRR


