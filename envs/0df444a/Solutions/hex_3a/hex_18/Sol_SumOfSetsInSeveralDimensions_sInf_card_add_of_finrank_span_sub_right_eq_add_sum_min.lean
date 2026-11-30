-- Prove2me | solution 1 for SumOfSetsInSeveralDimensions.sInf_card_add_of_finrank_span_sub_right_eq_add_sum_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:12:25.978018+00:00
-- url     : https://prove2.me/submissions/a431430e-3a23-443c-81c5-affb4c4e7808

module
public import Definitions.hex_a8.hex_5a.Def_SumOfSetsInSeveralDimensions_AffineDim
public import Definitions.hex_6f.hex_6a.Def_SumOfSetsInSeveralDimensions_LowerBoundFunction
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Definitions.hex_40.hex_31.Def_SumOfSetsInSeveralDimensions_AffineDimSumset
public import Definitions.hex_6d.hex_a3.Def_SumOfSetsInSeveralDimensions_Construction
public import Definitions.hex_11.hex_d2.Def_SumOfSetsInSeveralDimensions_LowerBound
public import Definitions.hex_ad.hex_0a.Def_SumOfSetsInSeveralDimensions_MinCardAdd
public import Theorems.hex_04.hex_d5.Thm_SumOfSetsInSeveralDimensions_minCardAddOfDimRight_eq_sumsetCardLowerBound
public import Theorems.hex_42.hex_6e.Thm_Finset_affineDim_eq_finrank_span_sub
public import Theorems.hex_ae.hex_67.Thm_SumOfSetsInSeveralDimensions_sumsetCardLowerBound_eq


set_option autoImplicit true
@[expose] public section
public section
open SumOfSetsInSeveralDimensions
open Finset
open scoped Pointwise
variable {d m n : ℕ}
namespace SumOfSetsInSeveralDimensions
theorem _root_.solution (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hmn : m ≤ n) (hn : d + 1 ≤ n) :
    sInf {k | ∃ A B : Finset (Fin d → ℝ), #A = m ∧ #B = n ∧
      Module.finrank ℝ (Submodule.span ℝ (↑B - ↑B : Set (Fin d → ℝ))) = d ∧ #(A + B) = k} =
      n + ∑ j ∈ Icc 1 (m - 1), min d (n - j) := by
  simp_rw [← affineDim_eq_finrank_span_sub, ← sumsetCardLowerBound_eq]
  exact minCardAddOfDimRight_eq_sumsetCardLowerBound hd hm hmn hn
end SumOfSetsInSeveralDimensions
