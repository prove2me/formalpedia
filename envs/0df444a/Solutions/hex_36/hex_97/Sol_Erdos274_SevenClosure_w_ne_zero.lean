-- Prove2me | solution 1 for Erdos274.SevenClosure.w_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:56.836958+00:00
-- url     : https://prove2.me/submissions/bc9d6135-df18-4239-87e1-6cb58209024f

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_a0.hex_ea.Thm_Erdos274_ExpWeight_w_ne_zero

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.SevenClosure
theorem _root_.solution (hr0 : ∀ k, r k ≠ 0) (z : ι → ℕ) : w r z ≠ 0 := ExpWeight.w_ne_zero hr0 z
end Erdos274.SevenClosure
