-- Prove2me | Definitions.hex_02.hex_8f.Def_Prove2MeErdosBlockingTranslationPlanes
-- name    : Prove2MeErdosBlockingTranslationPlanes
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:28:16.912473+00:00
-- url     : https://prove2.me/theorems/028f8458-08d6-59df-b4b3-50824dd04518
-- title:
--   Uniform bounds on blocking-set secants in finite translation planes — definitions
-- statement:
--   A spread partitions the nonzero vectors into subspaces of the specified dimension. Points are affine vectors or directions at infinity. A completed affine line adds its one direction to a coset. The remaining line is the set of all directions. The blocking condition counts actual intersections with both kinds of lines.
-- source:
--   Erdős Problem 1159, translation planes of bounded kernel dimension and characteristic, https://www.erdosproblems.com/1159

import Mathlib

namespace Prove2MeErdosBlockingTranslationPlanes

abbrev Vector (K : Type*) (e : ℕ) := Fin (2*e) → K
abbrev Direction {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) :=
  {D : Submodule K (Vector K e) // D ∈ S}
abbrev Point {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) :=
  Vector K e ⊕ Direction S

def Spread {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) : Prop :=
  (∀ D ∈ S, Module.finrank K D=e) ∧
  ∀ v : Vector K e, v ≠ 0 → ∃! D : Submodule K (Vector K e), D ∈ S ∧ v ∈ D

def projectiveLine {K : Type*} [Field K] {e : ℕ} {S : Finset (Submodule K (Vector K e))}
    (D : Direction S) (a : Vector K e) : Set (Point S) :=
  {x | match x with
  | .inl v => v-a ∈ D.val
  | .inr E => E=D}

def infinity {K : Type*} [Field K] {e : ℕ} (S : Finset (Submodule K (Vector K e))) : Set (Point S) :=
  Set.range Sum.inr

def bound (p d e : ℕ) : ℕ :=
  if e+1 ≤ d then 1+p^e*((p^(e+1)-1)/(p-1)) else p^(e^2)+1

end Prove2MeErdosBlockingTranslationPlanes


