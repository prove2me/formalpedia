-- Prove2me | Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
-- name    : ErdosPaperI_RationalLP
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:09:50.84614+00:00
-- url     : https://prove2.me/theorems/264c1806-62f7-427f-8cd1-f3c6329089c3
-- title:
--   Rational LP
-- statement:
--   Definitions and structural lemmas for Rational LP, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
namespace FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
structure PrimalFeasible (A : I → E → K) where
  weight : I → K
  weight_nonneg : ∀ i, 0 ≤ weight i
  capacity : ∀ e, ∑ i, A i e * weight i ≤ 1
structure DualFeasible (A : I → E → K) (g : I → K) where
  price : E → K
  price_nonneg : ∀ e, 0 ≤ price e
  demand : ∀ i, g i ≤ ∑ e, A i e * price e
variable {A : I → E → K} {g : I → K}
def primalValue (g : I → K) (p : PrimalFeasible A) : K := ∑ i, g i * p.weight i
def dualValue (d : DualFeasible A g) : K := ∑ e, d.price e
end FiniteLP.Rat


