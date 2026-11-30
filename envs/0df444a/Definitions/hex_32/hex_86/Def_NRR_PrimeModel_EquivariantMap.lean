-- Prove2me | Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
-- name    : NRR_PrimeModel_EquivariantMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:10:45.872026+00:00
-- url     : https://prove2.me/theorems/3286eae5-ac00-5373-b623-dfa83f107f39
-- title:
--   Equivariant Map
-- statement:
--   Definitions and structural lemmas for Equivariant Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
set_option autoImplicit true
namespace NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}
def IsPrimeEquivariant
    [MulAction (PrimeSymmetry hp) X]
    [MulAction (PrimeSymmetry hp) Y]
    (f : X → Y) : Prop :=
  ∀ (g : PrimeSymmetry hp) (x : X), f (g • x) = g • f x
def IsPrimeInvariant
    [MulAction (PrimeSymmetry hp) X]
    (S : Set X) : Prop :=
  ∀ (g : PrimeSymmetry hp) (x : X), x ∈ S → g • x ∈ S
def PrimeSymmetry.smulParamProd
    [MulAction (PrimeSymmetry hp) X]
    (g : PrimeSymmetry hp) (z : P × X) : P × X :=
  (z.1, g • z.2)
def IsPrimeEquivariantHomotopy
    [MulAction (PrimeSymmetry hp) X]
    [MulAction (PrimeSymmetry hp) Y]
    (H : X × Set.Icc (0 : ℝ) 1 → Y) : Prop :=
  ∀ (g : PrimeSymmetry hp) (x : X) (t : Set.Icc (0 : ℝ) 1),
    H (g • x, t) = g • H (x, t)
end NRR


