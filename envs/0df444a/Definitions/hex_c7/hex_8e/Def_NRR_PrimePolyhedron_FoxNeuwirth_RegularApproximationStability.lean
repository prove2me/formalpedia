-- Prove2me | Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:13:27.571059+00:00
-- url     : https://prove2.me/theorems/c78ef3e5-b2ac-556f-8e56-bd9848276ec8
-- title:
--   Regular Approximation Stability
-- statement:
--   Definitions and structural lemmas for Regular Approximation Stability, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RegularApproximationStability.lean

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace RefinedAffineMap
variable {p : Nat}
def PositiveRaySkeletonFree
    (hp : Nat.Prime p) (N : Nat) (F : ContinuousCoordinateMap p) : Prop :=
  ∀ (q : TopCell hp N) (w : StandardSimplex (p - 1)),
    (∀ r : Fin (p - 1),
      value hp N F q w (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        value hp N F q w (ReferenceAffineOrbitCount.lastLabel hp)) →
    0 < coordinateMean hp.pos (value hp N F q w) →
    StandardSimplex.IsInterior w
structure StableRegularApproximation
    (hp : Nat.Prime p) (F : ContinuousCoordinateMap p)
    extends RegularApproximation hp F where
  positiveRaySkeletonFree :
    PositiveRaySkeletonFree hp toRegularApproximation.level toRegularApproximation.map
namespace StableRegularApproximation
noncomputable def zeroCount
    {hp : Nat.Prime p} {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F) : ZMod p :=
  A.toRegularApproximation.zeroCount
end StableRegularApproximation
def StableHomotopyInvarianceTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p)
    (F₀ F₁ : EquivariantCoordinateHomotopy.ZeroFreeMap hp)
    (H : EquivariantCoordinateHomotopy.ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map),
      A₀.zeroCount = A₁.zeroCount
end RefinedAffineMap
end FoxNeuwirthOrderComplex
end NRR


