-- Prove2me | Definitions.hex_b4.hex_29.Def_P10A_PairwiseIntersectionModel
-- name    : P10A_PairwiseIntersectionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:03:45.08871+00:00
-- url     : https://prove2.me/theorems/b4295bd6-2903-5739-8754-9711d1f7693d
-- title:
--   Weighted Boolean-feature pairwise intersection score
-- statement:
--   A finite rational weighted Boolean-feature approximation and its pairwise-intersection score.
-- source:
--   Scoped algebraic certificate component of the P10-A weighted-subcube analysis.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace P10AExpansion

def indicator (b : Bool) : ℚ := if b then 1 else 0

def approx {ι α : Type*} (I : Finset ι) (a : ι → ℚ) (C : ι → α → Bool) (x : α) : ℚ :=
  ∑ i ∈ I, a i * indicator (C i x)

def score {ι α : Type*} (I : Finset ι) (S : Finset α) (a : ι → ℚ)
    (C : ι → α → Bool) (F : α → Bool) : ℚ :=
  (∑ i ∈ I, ∑ j ∈ I, a i * a j * (∑ x ∈ S, indicator (C i x && C j x))) -
    2 * (∑ i ∈ I, a i * (∑ x ∈ S, indicator (C i x && F x))) +
      (∑ x ∈ S, indicator (F x))

end P10AExpansion


