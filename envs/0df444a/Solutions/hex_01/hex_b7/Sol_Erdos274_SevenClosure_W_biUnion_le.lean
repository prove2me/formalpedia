-- Prove2me | solution 1 for Erdos274.SevenClosure.W_biUnion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:51:31.198817+00:00
-- url     : https://prove2.me/submissions/abb96032-4d76-4dc0-8801-3887d3ce1ec8

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_fc.hex_67.Thm_Erdos274_ExpWeight_W_biUnion_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
namespace Erdos274.SevenClosure
theorem _root_.solution {α : Type*} (r : ι → ℝ≥0∞) (s : Finset α)
    (S : α → Set (ι → ℕ)) :
    W r (⋃ x ∈ s, S x) ≤ ∑ x ∈ s, W r (S x) := ExpWeight.W_biUnion_le r s S
end Erdos274.SevenClosure
