-- Prove2me | solution 1 for Erdos274.ExpWeight.W_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:20:07.782981+00:00
-- url     : https://prove2.me/submissions/a5b6cfbc-28aa-4244-bd2f-e8ce92d89471

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_a8.hex_23.Thm_Erdos274_ExpWeight_w_add
public import Theorems.hex_a2.hex_50.Thm_Erdos274_ExpWeight_add_mem_shift

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution (e : ι → ℕ) (S : Set (ι → ℕ)) : W r (shift e S) = w r e * W r S := by
  have hinj : Function.Injective (· + e : (ι → ℕ) → ι → ℕ) := add_left_injective e
  have hsupp : Function.support ((shift e S).indicator (w r)) ⊆ range (· + e) :=
    (support_indicator_subset).trans (image_subset_range _ _)
  rw [W, ← hinj.tsum_eq hsupp, W, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [indicator_of_mem (add_mem_shift hy), indicator_of_mem hy, w_add, mul_comm]
  · rw [indicator_of_notMem, indicator_of_notMem hy, mul_zero]
    rintro ⟨y', hy', h⟩
    exact hy (hinj h ▸ hy')
end Erdos274.ExpWeight
