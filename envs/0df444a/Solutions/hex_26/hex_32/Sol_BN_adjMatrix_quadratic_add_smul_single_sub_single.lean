-- Prove2me | solution 1 for BN.adjMatrix_quadratic_add_smul_single_sub_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:37:15.383081+00:00
-- url     : https://prove2.me/submissions/e6acc21d-1402-404b-ba62-722ca717e78b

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
import Theorems.hex_8c.hex_71.Thm_BN_add_smul_e_sub_e_apply
import Theorems.hex_e7.hex_ec.Thm_BN_adjMatrix_quadratic_e_sub_e
import Theorems.hex_62.hex_aa.Thm_BN_adjMatrix_dotProduct_e_sub_e
import Theorems.hex_64.hex_e0.Thm_BN_adjMatrix_quadratic_symm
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
    {i j : V} (hij : ¬ G.Adj i j) (hne : i ≠ j) (y : V → ℝ) (t : ℝ)
    (hti : 0 ≤ y i + t) (htj : 0 ≤ y j - t) :
    (y + t • (e i - e j)) ⬝ᵥ G.adjMatrix ℝ *ᵥ (y + t • (e i - e j)) =
      y ⬝ᵥ G.adjMatrix ℝ *ᵥ y +
        2 * t * ((G.adjMatrix ℝ *ᵥ y) i - (G.adjMatrix ℝ *ᵥ y) j) := by
  set d := e i - e j
  have hi : 0 ≤ (y + t • (e i - e j)) i := by
    simpa [add_smul_e_sub_e_apply hne, hne] using hti
  have hj : 0 ≤ (y + t • (e i - e j)) j := by
    rw [add_smul_e_sub_e_apply hne, if_neg hne.symm, if_pos rfl]
    exact htj
  have _ := hi
  have _ := hj
  have hmul :
      G.adjMatrix ℝ *ᵥ (y + t • d) = G.adjMatrix ℝ *ᵥ y + t • G.adjMatrix ℝ *ᵥ d := by
    rw [mulVec_add, mulVec_smul]
  calc
    (y + t • d) ⬝ᵥ G.adjMatrix ℝ *ᵥ (y + t • d)
      = (y + t • d) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y + t • G.adjMatrix ℝ *ᵥ d) := by
          rw [hmul]
    _ = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y + t • G.adjMatrix ℝ *ᵥ d) +
          (t • d) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y + t • G.adjMatrix ℝ *ᵥ d) :=
          add_dotProduct _ _ _
    _ = y ⬝ᵥ G.adjMatrix ℝ *ᵥ y + y ⬝ᵥ (t • G.adjMatrix ℝ *ᵥ d) +
          ((t • d) ⬝ᵥ G.adjMatrix ℝ *ᵥ y + (t • d) ⬝ᵥ (t • G.adjMatrix ℝ *ᵥ d)) := by
          simp only [dotProduct_add, add_assoc]
    _ = y ⬝ᵥ G.adjMatrix ℝ *ᵥ y + t * (y ⬝ᵥ G.adjMatrix ℝ *ᵥ d) +
          (t * (d ⬝ᵥ G.adjMatrix ℝ *ᵥ y) + t * t * (d ⬝ᵥ G.adjMatrix ℝ *ᵥ d)) := by
          simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
    _ = y ⬝ᵥ G.adjMatrix ℝ *ᵥ y + t * (d ⬝ᵥ G.adjMatrix ℝ *ᵥ y) +
          (t * (d ⬝ᵥ G.adjMatrix ℝ *ᵥ y) + t * t * 0) := by
          rw [adjMatrix_quadratic_symm y d, adjMatrix_quadratic_e_sub_e hij hne]
    _ = y ⬝ᵥ G.adjMatrix ℝ *ᵥ y +
          2 * t * ((G.adjMatrix ℝ *ᵥ y) i - (G.adjMatrix ℝ *ᵥ y) j) := by
          rw [adjMatrix_dotProduct_e_sub_e]
          ring
end BN
