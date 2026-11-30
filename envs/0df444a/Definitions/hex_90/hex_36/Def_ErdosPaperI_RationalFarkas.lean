-- Prove2me | Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
-- name    : ErdosPaperI_RationalFarkas
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:09:54.504874+00:00
-- url     : https://prove2.me/theorems/9036a266-7021-4170-bd38-f34a7620a348
-- title:
--   Rational Farkas
-- statement:
--   Definitions and structural lemmas for Rational Farkas, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}
def Sat [Fintype N] (M : J → N → ℚ) (b : J → ℚ) (x : N → ℚ) : Prop :=
  ∀ j, ∑ k, M j k * x k ≤ b j
def Cert [Fintype J] [Fintype N] (M : J → N → ℚ) (b : J → ℚ) (y : J → ℚ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ (∀ k, ∑ j, y j * M j k = 0) ∧ ∑ j, y j * b j < 0
end FiniteLP.Rat


