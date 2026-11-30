-- Prove2me | solution 1 for BN.adjMatrix_quadratic_eq_sum_sq_sub_of_isClique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:06.987129+00:00
-- url     : https://prove2.me/submissions/741c0647-d0fa-425f-abfd-32d85b2ef0c4

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution
    {s : Set V} (hs : G.IsClique s) {y : V → ℝ}
    (hsupp : ∀ v, y v ≠ 0 → v ∈ s) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y = (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 := by
  have hprod : ∀ i j, ¬ G.Adj i j → i ≠ j → y i * y j = 0 := by
    intro i j hAdj hne
    by_contra h0
    exact hAdj (hs (hsupp i (left_ne_zero_of_mul h0))
      (hsupp j (right_ne_zero_of_mul h0)) hne)
  have hterm : ∀ i j,
      y i * y j =
        (if G.Adj i j then y i * y j else 0) + if i = j then y i * y j else 0 := by
    intro i j
    by_cases hAdj : G.Adj i j
    · have hne : i ≠ j := hAdj.ne
      rw [if_pos hAdj, if_neg hne]
      ring
    · by_cases hij : i = j
      · subst hij
        rw [if_neg hAdj, if_pos rfl]
        ring
      · rw [if_neg hAdj, if_neg hij, hprod i j hAdj hij]
        ring
  apply eq_sub_of_add_eq
  calc
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ y + ∑ i, y i ^ 2
      = (∑ i, ∑ j, if G.Adj i j then y i * y j else 0) +
          ∑ i, ∑ j, if i = j then y i * y j else 0 := by
          rw [G.dotProduct_mulVec_adjMatrix]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [pow_two]
    _ = ∑ i, ∑ j, y i * y j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => (hterm i j).symm
    _ = (∑ i, y i) ^ 2 := by
          rw [pow_two, Finset.sum_mul_sum]
end BN
