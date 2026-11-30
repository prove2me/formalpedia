-- Prove2me | Definitions.hex_53.hex_4b.Def_B66P0610
-- name    : B66P0610
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:21:23.027436+00:00
-- url     : https://prove2.me/theorems/534bb938-2003-5fae-b0ad-d6b1f083b2dc
-- title:
--   Square-free monomials on Boolean points
-- statement:
--   A word is its set of true coordinates. Evaluation of a square-free monomial is the indicator that its support is contained in that word.
-- source:
--   Formalized research result, inventory entry P06-10.

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BooleanPointInterpolation

/-- A Boolean word is its set of true coordinates. A square-free monomial is also a set. -/
def mon {ι K : Type} [DecidableEq ι] [Field K] (T x : Finset ι) : K := if T⊆x then 1 else 0
def polys (ι K : Type) [DecidableEq ι] [Field K] (d : ℕ) : Submodule K (Finset ι → K) :=
  Submodule.span K {v | ∃ T : Finset ι, T.card≤d ∧ v=mon T}
def rows {ι : Type} (K : Type) [DecidableEq ι] [Field K] (S : Finset (Finset ι)) (d : ℕ) : Set (S → K) :=
  {v | ∃ T : Finset ι, T.card≤d ∧ ∀ x : S, v x=mon T x.1}
def stepMask {ι K : Type} [DecidableEq ι] [Field K] {S : Finset (Finset ι)} (i : ι) : (S → K) →ₗ[K] (S → K) where
  toFun v x := if i∈x.1 then v x else 0
  map_add' f g := by ext x; by_cases h : i∈x.1 <;> simp [h]
  map_smul' t f := by ext x; by_cases h : i∈x.1 <;> simp [h]
noncomputable def nextRows {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {S : Finset (Finset ι)} (B : Finset (S → K)) := by
  classical exact B ∪ Finset.univ.biUnion (fun i : ι => B.image (stepMask i))

end BooleanPointInterpolation


