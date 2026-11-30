-- Prove2me | Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:24:38.798255+00:00
-- url     : https://prove2.me/theorems/fb9bdf94-7add-535d-b08b-fa64172a5bc5
-- title:
--   Stable Collar Comparison
-- statement:
--   Definitions and structural lemmas for Stable Collar Comparison, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarComparison.lean

import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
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
namespace EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
variable {p : Nat}
structure StableCollar
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) where
  N : Nat
  L : Nat
  m : Real
  positive : 0 < m
  prism : Result hp N L H m
  boundaryFixed : BoundaryFixed hp N L A₀ A₁ prism.assignment
namespace StableCollar
noncomputable def toRelativeResult
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (C : StableCollar hp H A₀ A₁) :
    RelativeResult hp C.N C.L H C.m where
  prism := C.prism
  lower := A₀
  upper := A₁
  boundaryFixed := C.boundaryFixed
end StableCollar
def StableCollarExistenceTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map),
      Nonempty (StableCollar hp H A₀ A₁)
def StableCollarComparisonTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    (C : StableCollar hp H A₀ A₁),
      A₀.zeroCount = A₁.zeroCount
noncomputable def RelativeResult.toStableCollar
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp}
    (H : ZeroFreeHomotopy hp F₀ F₁)
    {m : Real} (hm : 0 < m)
    (R : RelativeResult hp N L H m) :
    StableCollar hp H R.lower R.upper where
  N := N
  L := L
  m := m
  positive := hm
  prism := R.prism
  boundaryFixed := R.boundaryFixed
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


