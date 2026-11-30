-- Prove2me | solution 1 for HsVirial.toggleEdge_toggleEdge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:08.630129+00:00
-- url     : https://prove2.me/submissions/aef69c14-72ce-4fad-b4e2-fda0eeee75fe

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
omit [Fintype α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution (A : Finset α) (e : α) :
    toggleEdge (toggleEdge A e) e = A := by
  by_cases h : e ∈ A <;> simp [toggleEdge, h]
end HsVirial
